import OMAReductions.R_oeis_a006667_R2

/-!
# A006667, an orbit certificate through 1,179,647
Credit: @AtTheGallows

A block consists of eight shortcut iterations. For each of the 256
residues we store one coefficient and one constant as unsigned 16-bit
fields, starting from the low end. The table is checked against the
mathematical recurrence, and affine lifting proves it for all inputs.

The twenty residues modulo 288 are the intersection of the forward
and inverse tests. Splitting 4096 rows into smaller blocks bounds the
space needed for each kernel evaluation. The classification theorem proves
termination and excludes fixed points throughout the interval. The only
starts with too many odd steps are 27 and 31.
-/
open OMA.S_oeis_a006667 Function
namespace HaslerFinite
def table : ℕ := 0x19a019a1088a088b02d802d902d802d902cf02d900f200f300ee00f300f200f300ec00f300ec00f3005000510050005100e900f300e900f3001a001b005000510803088b004c0051004c0051004c005102a202d9001a001b029c02d9001a001b029502d9004a0051004a0051004a00510008000900080009028702d9001a001b027e02d9027e02d9004700510047005100d100f3004700510017001b0047005100ce00f300ce00f3000800090008000900ca00f300ca00f30043005100080009025102d9025102d90016001b0016001b004100510016001b004000510016001b00be00f300070009000700090007000900bc00f300bc00f3003e0051000800090668088b00b600f300b600f300b600f300b300f30014001b003b00510014001b00af00f300af00f30014001b0014001b0013001b0013001b0013001b0014001b00a700f300380051003800510038005100a400f30002000305b1088b0002000301df02d900a100f300a100f300a100f30035005100350051009b00f3000200030557088b009800f3009800f3009800f301bd02d90011001b003100510011001b0010001b0010001b0011001b0011001b002f0051002f0051002f00510011001b008900f3008900f30005000900050009008600f300050009018b02d900050009002b0051002c0051002c0051002c0051000e001b000e001b007d00f3000200030445088b016c02d9007900f3007900f3007600f300280051015e02d9002800510026005100260051000d001b000d001b002500510025005100040009000d001b013f02d9006b00f3006b00f3006b00f3006700f300040009006500f300040009037a088b000b001b000b001b000b001b000b001b000b001b005e00f300040009005b00f3005b00f3000a001b000a001b010702d9000a001b001d0051000a001b001c0051001c0051000100030001000300f202d900f202d9005000f300010003004c00f3004c00f3001a0051001a00510008001b001a0051004700f3001a005100ce02d90008001b0008001b0008001b00160051001600510007001b0001000300b602d900b602d900140051001400510013005100140051003800f30014005100a102d900a102d9000200090002000900110051001100510011005100020009008902d90005001b0005001b0005001b000e005100020009007902d900020009002600f3000d0051000d0051000d00510004001b0004001b000b005100020009005b02d9000a0051000a0051000a005100f2088b00010009001a00f30001000900080051000800510001000900010009001400f3001400f30002001b0001000900050051000500510002001b0002001b000400510002001b000a00f30002001b000800f30001001b0001001b0001001b00020051000200510001005100000001
def slope (r : ℕ) := (table >>> (32*r)) % 65536
def offset (r : ℕ) := (table >>> (32*r+16)) % 65536

def leap (x : ℕ) := slope (x%256) * (x/256) + offset (x%256)

def down (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, x => Nat.ble (2*x) n || down n k (leap x)

def test (n : ℕ) := Nat.ble n 512 || down n 32 (leap n)
def rs : List ℕ :=
  [7,15,27,39,63,79,91,111,123,127,135,159,187,199,207,219,223,231,255,271]

def row (i : ℕ) : Bool := rs.all (fun r => test (288*i+r))

def all : ℕ → ℕ → Bool
  | 0, a => row a
  | k+1, a => all k a && all k (a + 2^k)

def short (x : ℕ) : ℕ := if x%2 = 0 then x/2 else (3*x+1)/2

def mulFactor : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, x => mulFactor k (short x) * (if x%2 = 0 then 1 else 3)

lemma shifted (r y : ℕ) :
    short (r+2*y) = short r + (if r%2 = 0 then 1 else 3)*y := by
  unfold short
  rw [Nat.add_mul_mod_self_left]
  split <;> omega

lemma affine (k r q : ℕ) :
    short^[k] (r+2^k*q) = mulFactor k r*q + short^[k] r := by
  induction k generalizing r q with
  | zero => simp [mulFactor,Nat.add_comm]
  | succ k ih =>
    rw [iterate_succ_apply,iterate_succ_apply,pow_succ',Nat.mul_assoc,shifted,
      mulFactor, mul_left_comm (if r%2 = 0 then 1 else 3), ih, Nat.mul_assoc]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4000 in
lemma table_ok : ∀ r : Fin 256, slope r.val = mulFactor 8 r.val ∧
    offset r.val = short^[8] r.val := by decide +kernel

lemma leap_ok (x : ℕ) : leap x = short^[8] x := by
  have t := table_ok ⟨x%256,by omega⟩
  dsimp only at t
  have e := affine 8 (x%256) (x/256)
  rw [show (2:ℕ)^8 = 256 by decide,Nat.mod_add_div] at e
  rw [leap,t.1,t.2,e]

lemma realise (k x : ℕ) :
    ∃ i, k ≤ i ∧ i ≤ 2*k ∧ T^[i] x = short^[k] x := by
  induction k generalizing x with
  | zero => exact ⟨0,le_rfl,le_rfl,rfl⟩
  | succ k ih =>
    obtain ⟨i,h1,h2,hi⟩ := ih (short x)
    rw [iterate_succ_apply,← hi]
    by_cases h : x%2 = 0
    · refine ⟨i+1,by omega,by omega,?_⟩
      rw [iterate_succ_apply,show T x = short x by simp [T,short,h]]
    · have ht : T (T x) = short x := by
        rw [show T x = 3*x+1 by simp [T,h]]
        simp [T,short,h,show (3*x+1)%2=0 by omega]
      exact ⟨i+2,by omega,by omega, by rw [iterate_succ_apply,iterate_succ_apply,ht]⟩

lemma found (n k x : ℕ) (h : down n k x = true) :
    ∃ i, i+16 ≤ 16*k ∧ 2*T^[i] x ≤ n := by
  induction k generalizing x with
  | zero => simp [down] at h
  | succ k ih =>
    rw [down,Bool.or_eq_true,Nat.ble_eq] at h
    rcases h with hit|tail
    · exact ⟨0,by omega,hit⟩
    obtain ⟨i,hi,small⟩ := ih (leap x) tail
    obtain ⟨u,hu,hv,eq⟩ := realise 8 x
    refine ⟨i+u,by omega,?_⟩
    rw [iterate_add_apply,eq,← leap_ok]
    exact small

lemma test_ok (n : ℕ) (hn : 512 < n) (h : test n = true) :
    ∃ i, 0 < i ∧ i ≤ 512 ∧ 2 * T^[i] n ≤ n := by
  rw [test,Bool.or_eq_true,Nat.ble_eq] at h
  obtain ⟨i,hi,small⟩ := found n 32 (leap n) (h.resolve_left (by omega))
  obtain ⟨u,hu,hv,eq⟩ := realise 8 n
  refine ⟨i+u,by omega,by omega,?_⟩
  rw [iterate_add_apply,eq,← leap_ok]
  exact small

lemma all_ok (k a : ℕ) (h : all k a = true)
    (q : ℕ) (lo : a ≤ q) (hi : q < a + 2^k) : row q = true := by
  induction k generalizing a with
  | zero =>
    rw [all] at h
    rw [show q = a by simp at hi; omega]
    exact h
  | succ k ih =>
    rw [all,Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases hc : q < a + 2^k
    · exact ih _ h.1 lo hc
    · exact ih _ h.2 (by omega) (by omega)

lemma list_ok (n : ℕ)
    (f : n%32 = 7 ∨ n%32 = 15 ∨ n%32 = 27 ∨ n%32 = 31)
    (a : n%3 ≠ 2) (b : n%9 ≠ 4) : n%288 ∈ rs := by
  have check : ∀ r : Fin 288, (r.val%32 = 7 ∨ r.val%32 = 15 ∨
      r.val%32 = 27 ∨ r.val%32 = 31) → r.val%3 ≠ 2 → r.val%9 ≠ 4 →
        r.val ∈ rs := by decide +kernel
  apply check ⟨n%288,by omega⟩
  · dsimp only
    rw [Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 288)]
    exact f
  · dsimp only
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 288)]
    exact a
  · dsimp only
    rw [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 288)]
    exact b

lemma result (batch : all 12 0 = true) (n : ℕ) (hn : 512 < n)
    (hb : n < 1179648)
    (f : n%32 = 7 ∨ n%32 = 15 ∨ n%32 = 27 ∨ n%32 = 31)
    (a : n%3 ≠ 2) (b : n%9 ≠ 4) :
    ∃ i, 0 < i ∧ i ≤ 512 ∧ 2 * T^[i] n ≤ n := by
  have e := all_ok 12 0 batch (n/288) (Nat.zero_le _) (by norm_num; omega)
  rw [row,List.all_eq_true] at e
  have h := e (n%288) (list_ok n f a b)
  rw [Nat.div_add_mod] at h
  exact test_ok n hn h

lemma combine (k a : ℕ) (left : all k a = true) (right : all k (a+2^k) = true) :
    all (k+1) a = true := by rw [all,left,right]; rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block0 : all 6 0 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block64 : all 6 64 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block128 : all 6 128 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block192 : all 6 192 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block256 : all 6 256 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block320 : all 6 320 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block384 : all 6 384 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block448 : all 6 448 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block512 : all 6 512 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block576 : all 6 576 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block640 : all 6 640 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block704 : all 6 704 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block768 : all 6 768 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block832 : all 6 832 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block896 : all 6 896 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block960 : all 6 960 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1024 : all 6 1024 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1088 : all 6 1088 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1152 : all 6 1152 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1216 : all 6 1216 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1280 : all 6 1280 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1344 : all 6 1344 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1408 : all 6 1408 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1472 : all 6 1472 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1536 : all 6 1536 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1600 : all 6 1600 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1664 : all 6 1664 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1728 : all 6 1728 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1792 : all 6 1792 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1856 : all 6 1856 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1920 : all 6 1920 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block1984 : all 6 1984 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2048 : all 6 2048 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2112 : all 6 2112 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2176 : all 6 2176 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2240 : all 6 2240 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2304 : all 6 2304 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2368 : all 6 2368 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2432 : all 6 2432 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2496 : all 6 2496 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2560 : all 6 2560 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2624 : all 6 2624 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2688 : all 6 2688 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2752 : all 6 2752 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2816 : all 6 2816 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2880 : all 6 2880 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block2944 : all 6 2944 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3008 : all 6 3008 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3072 : all 6 3072 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3136 : all 6 3136 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3200 : all 6 3200 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3264 : all 6 3264 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3328 : all 6 3328 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3392 : all 6 3392 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3456 : all 6 3456 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3520 : all 6 3520 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3584 : all 6 3584 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3648 : all 6 3648 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3712 : all 6 3712 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3776 : all 6 3776 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3840 : all 6 3840 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3904 : all 6 3904 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block3968 : all 6 3968 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma block4032 : all 6 4032 = true := by decide +kernel

lemma batch : all 12 0 = true :=
  (combine 11 0 (combine 10 0 (combine 9 0 (combine 8 0 (combine 7 0 (combine 6 0 block0 block64) (combine 6 128 block128 block192)) (combine 7 256 (combine 6 256 block256 block320) (combine 6 384 block384 block448))) (combine 8 512 (combine 7 512 (combine 6 512 block512 block576) (combine 6 640 block640 block704)) (combine 7 768 (combine 6 768 block768 block832) (combine 6 896 block896 block960)))) (combine 9 1024 (combine 8 1024 (combine 7 1024 (combine 6 1024 block1024 block1088) (combine 6 1152 block1152 block1216)) (combine 7 1280 (combine 6 1280 block1280 block1344) (combine 6 1408 block1408 block1472))) (combine 8 1536 (combine 7 1536 (combine 6 1536 block1536 block1600) (combine 6 1664 block1664 block1728)) (combine 7 1792 (combine 6 1792 block1792 block1856) (combine 6 1920 block1920 block1984))))) (combine 10 2048 (combine 9 2048 (combine 8 2048 (combine 7 2048 (combine 6 2048 block2048 block2112) (combine 6 2176 block2176 block2240)) (combine 7 2304 (combine 6 2304 block2304 block2368) (combine 6 2432 block2432 block2496))) (combine 8 2560 (combine 7 2560 (combine 6 2560 block2560 block2624) (combine 6 2688 block2688 block2752)) (combine 7 2816 (combine 6 2816 block2816 block2880) (combine 6 2944 block2944 block3008)))) (combine 9 3072 (combine 8 3072 (combine 7 3072 (combine 6 3072 block3072 block3136) (combine 6 3200 block3200 block3264)) (combine 7 3328 (combine 6 3328 block3328 block3392) (combine 6 3456 block3456 block3520))) (combine 8 3584 (combine 7 3584 (combine 6 3584 block3584 block3648) (combine 6 3712 block3712 block3776)) (combine 7 3840 (combine 6 3840 block3840 block3904) (combine 6 3968 block3968 block4032))))))

open OMA.R_oeis_a006667_R2

lemma descent : H1 := result batch

lemma finite_tail (n : ℕ) :
    n < 1179648 → 512 < n → ∀ s, T^[s] n = 1 → (∀ k < s, T^[k] n ≠ 1) → tripl n s < n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro upper hn s hit first
    by_contra! bad
    have hns : n ≤ s := by have := half_bound n s; omega
    have high (i : ℕ) (hi : i ≤ n) :=
      tail_large hn hi (hi.trans hns) hit first bad
    have avoid := no_meeting hn hit first bad (fun m hm => ih m hm (hm.trans upper))
    have rev := reverse_filter hn (fun m hp hm j =>
      avoid 0 (by omega) m hp hm (by omega) j)
    have fwd := forward_filter hn (by
      intro i hi
      by_cases h : n ≤ T^[i] n
      · exact Or.inr h
      left
      by_contra! hlow
      have hp := high i (by omega)
      exact avoid i (by omega) (T^[i] n) (by omega) (by omega) hlow 0 rfl)
    obtain ⟨i,hi,hi',he⟩ := descent n hn upper fwd rev.1 rev.2
    have hp := high i (by omega)
    exact avoid i (by omega) (T^[i] n) (by omega) (by omega) (by omega) 0 rfl

theorem verified (n s : ℕ) (hn : 1 ≤ n) (upper : n < 1179648)
    (hit : T^[s] n = 1) (first : ∀ k < s, T^[k] n ≠ 1) :
    tripl n s ≠ n ∧ (42 ≤ n → tripl n s < n) := by
  by_cases h : n ≤ 512
  · exact (small_start hn h hit first).2
  have strict := finite_tail n upper (by omega) s hit first
  exact ⟨strict.ne,fun _ => strict⟩


/-- The sentinel in the small-input test can only disappear at a hit. -/
lemma readout (fuel n : ℕ) :
    let update := fun (p : ℕ → ℕ) (x : ℕ) => if x = 1 then 0 else x%2 + p (T x)
    update^[fuel] (fun _ => 1000) n < 1000 → ∃ s, T^[s] n = 1 := by
  dsimp only
  induction fuel generalizing n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    by_cases h : n = 1
    · exact fun _ => ⟨0,h⟩
    rw [if_neg h]
    intro hc
    obtain ⟨s,hs⟩ := ih (T n) (lt_of_le_of_lt (Nat.le_add_left _ _) hc)
    exact ⟨s+1,by rw [iterate_succ_apply,hs]⟩

lemma suffix (n j : ℕ) (h : ∃ s, T^[s] n = 1) : ∃ s, T^[s] (T^[j] n) = 1 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    obtain ⟨s,hs⟩ := ih
    rw [iterate_succ_apply']
    cases s with
    | zero =>
      change T^[j] n = 1 at hs
      exact ⟨2,by rw [hs]; decide⟩
    | succ k =>
      rw [iterate_succ_apply] at hs
      exact ⟨k,hs⟩

/-- Both the inverse and forward exclusions also work for a least
nonterminating input, without any restriction on the meeting time. -/
theorem terminates (n : ℕ) :
    0 < n → n < 1179648 → ∃ s, T^[s] n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn upper
    by_cases h : n ≤ 512
    · have e := base_table ⟨n-1,by omega⟩
      dsimp only at e
      rw [Nat.sub_add_cancel hn] at e
      exact readout 150 n (e.1.trans_lt (by decide))
    have high : 512 < n := by omega
    by_contra ne
    have pos (i : ℕ) : 0 < T^[i] n := by
      induction i with
      | zero => exact hn
      | succ i p => rw [iterate_succ_apply',T]; split <;> omega
    have avoid (i m : ℕ) (hp : 0 < m) (hm : m < n) (j : ℕ) :
        T^[i] n ≠ T^[j] m := by
      intro e
      obtain ⟨u,hu⟩ := suffix m j (ih m hm hp (hm.trans upper))
      exact ne ⟨u+i,by rw [iterate_add_apply,e,hu]⟩
    have rev := reverse_filter high (avoid 0)
    have fwd := forward_filter high (by
      intro i _
      right
      exact le_of_not_gt fun lt => avoid i _ (pos i) lt 0 rfl)
    obtain ⟨i,_,_,he⟩ := descent n high upper fwd rev.1 rev.2
    exact avoid i _ (pos i) (by omega) 0 rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
lemma exceptions :
    let update := fun (p : ℕ → ℕ) (x : ℕ) => if x = 1 then 0 else x%2 + p (T x)
    ∀ r : Fin 41, let n := r.val+1
                   let c := update^[150] (fun _ => 1000) n
                   c < 1000 ∧ (n ≤ c ↔ n = 27 ∨ n = 31) := by decide +kernel

/-- Every positive start below the cutoff reaches 1. The only two
first-arrival counts at least the input are strict overshoots. -/
theorem classification (n : ℕ) (hn : 0 < n) (upper : n < 1179648) :
    ∃ s, T^[s] n = 1 ∧ (∀ k < s, T^[k] n ≠ 1) ∧ tripl n s ≠ n ∧
      (n ≤ tripl n s ↔ n = 27 ∨ n = 31) := by
  classical
  have ex := terminates n hn upper
  let s := Nat.find ex
  have hit : T^[s] n = 1 := Nat.find_spec ex
  have first : ∀ i < s, T^[i] n ≠ 1 := fun _ hi => Nat.find_min ex hi
  have h := verified n s hn upper hit first
  refine ⟨s,hit,first,h.1,?_⟩
  by_cases hb : 42 ≤ n
  · have := h.2 hb
    omega
  have e := exceptions ⟨n-1,by omega⟩
  dsimp only at e
  rw [Nat.sub_add_cancel hn] at e
  rw [run_count 150 n s hit first e.1]
  exact e.2

end HaslerFinite

theorem OMA.solution : OMA.R_oeis_a006667_R2.H1 := HaslerFinite.descent
