/- Peso armónico de los instantes de crecimiento exponencial. -/
import AlturaRepetida
namespace Camaleonas.Repeticiones
open Salidas Huecos Finset Real
variable {d e x n b K : ℕ} {p : Parte} {S : Finset Parte}

def alta (x b r t : ℕ) : ℝ :=
  if 2^(b+t)<(iterar t x+1)^r then 1 else 0

theorem bloques (hb : 0<b) (k l : ℕ) : masa b (k*l)≤k*masa b l := by
  induction k with
  | zero => simp [masa,suma]
  | succ k ih =>
    have hi : masa (b+k*l) l≤masa b l := by
      unfold masa suma
      apply sum_le_sum
      intro i _
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) l,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) l)]
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (suma_partir b (k*l) l (fun _ => 1)).le.trans (add_le_add ih hi)

theorem hasta (b : ℕ) {l m : ℕ} (h : l≤m) : masa b l≤masa b m := by
  unfold masa suma
  apply sum_le_sum_of_subset_of_nonneg (range_mono h)
  intros; positivity

theorem precio_altura (hp : Palabra x n p) (hs : SinRetorno x p)
    (hb : x<2^b) (hb' : 0<b) (hd : 0<d) (he : 2*3^d≤2^e) (hr : Repite d e p)
    (hg : b+p.a<K*p.h) :
    masa (b+p.a) p.l≤↑((K+2)*(2*d):ℕ)*
      ∑ t ∈ Ico p.a (p.a+p.l), alta x b (2*d*(K+1)) t/((b:ℝ)+t) := by
  let L := (p.h-1)/(2*d)+1
  have hv := hp.positivo
  have hm : L≤p.l := by
    have := Nat.div_le_self (p.h-1) (2*d)
    have := hp.cabe
    unfold L; omega
  have hu : p.h≤2*d*L := by
    have hj := Nat.mod_add_div (p.h-1) (2*d)
    have ht := Nat.mod_lt (p.h-1) (by omega : 0<2*d)
    unfold L; rw [mul_add,mul_one]; omega
  have ht : p.l≤(K+2)*(2*d)*L := by
    rw [mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left (K+2) hu)
    rw [add_mul]
    have := longitud hp hs hb
    omega
  refine (hasta (b+p.a) ht).trans ((bloques (by omega) _ _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←intervalo]
  have hz : Ico p.a (p.a+L) ⊆ Ico p.a (p.a+p.l) :=
    fun t h => mem_Ico.mpr ⟨(mem_Ico.mp h).1,by have := (mem_Ico.mp h).2; omega⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hz (f:=fun t =>
    alta x b (2*d*(K+1)) t/((b:ℝ)+t)) (by intros; unfold alta; split <;> positivity))
  apply sum_le_sum
  intro t ht'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (mem_Ico.mp ht').1
  have hi := (mem_Ico.mp ht').2
  unfold L at hi
  have hh := (Nat.le_div_iff_mul_le (by omega : 0<2*d)).mp
    (show i≤(p.h-1)/(2*d) by omega)
  rw [mul_comm] at hh
  rw [alta,if_pos (altura_tramo hp hs hd he hr hg (show 2*d*i<p.h by omega))]

#print axioms bloques
#print axioms hasta
#print axioms precio_altura
end Camaleonas.Repeticiones
