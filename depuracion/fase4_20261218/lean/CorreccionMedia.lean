import CuentaTreinta
import ImparesSocio

/- Momentos exactos sobre cualquier progresión de paso impar. -/
namespace CorreccionMedia
open Salidas Reinicios Cota Finset

def factor (m x : ℕ) := 3^peso m x
def resto (m x : ℕ) := 2^m * iterar m x - factor m x * x

theorem afin (m x : ℕ) :
    resto m x + factor m x * x = 2^m * iterar m x :=
  Nat.sub_add_cancel (BasesPadres.cota m x)

theorem descomponer (m x : ℕ) :
    factor (m+1) x = 3^(x%2) * factor m (T x) ∧
    resto (m+1) x = 2 * resto m (T x) + x%2 * factor m (T x) := by
  have g : factor (m+1) x = 3^(x%2) * factor m (T x) := by
    unfold factor
    rw [peso,pow_add]
  refine ⟨g,?_⟩
  have c : 2*T x = 3^(x%2)*x + x%2 := by
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [T,e] <;> omega
  apply Nat.add_right_cancel (m:=factor (m+1) x * x)
  rw [afin,g,iterar,pow_succ']
  calc
    _ = 2*(resto m (T x) + factor m (T x)*T x) := by rw [afin,mul_assoc]
    _ = 2*resto m (T x) + factor m (T x)*(2*T x) := by ring
    _ = _ := by rw [c]; ring

theorem medias (m a b : ℕ) (hb : b%2=1) :
    (∑ i∈range (2^m), factor m (a+b*i)) = 4^m ∧
    4 * (∑ i∈range (2^m), resto m (a+b*i)) = m * 4^m := by
  induction m generalizing a b with
  | zero => simp [resto,factor,peso,iterar]
  | succ m ih =>
    have rama (e : ℕ) :
        (∑ i∈range (2^m), factor (m+1) (a+b*(2*i+e)))=3^((a+b*e)%2)*4^m ∧
        4 * (∑ i∈range (2^m), resto (m+1) (a+b*(2*i+e))) =
          2 * (m * 4^m) + 4 * ((a+b*e)%2 * 4^m) := by
      let c := 3^((a+b*e)%2)*b
      have hc : c%2=1 := by unfold c; rw [Nat.mul_mod,hb]; norm_num [Nat.pow_mod]
      have d (i : ℕ) : (a+b*(2*i+e))%2 = (a+b*e)%2 ∧
          T (a+b*(2*i+e)) = T (a+b*e)+c*i := by
        rw [show a+b*(2*i+e)=a+b*e+2*(b*i) by ring]
        unfold c
        simpa only [pow_zero,one_mul,←mul_assoc] using bit (a+b*e) 0 (b*i)
      obtain ⟨u,v⟩ := ih (T (a+b*e)) c hc
      constructor
      · simp only [fun x => (descomponer m x).1, fun i => (d i).1, fun i => (d i).2,←mul_sum,u]
      · simp only [fun x => (descomponer m x).2, fun i => (d i).1, fun i => (d i).2,
          sum_add_distrib,←mul_sum]
        rw [u,mul_add,mul_left_comm 4 2,v]
    rw [pow_succ' 2,Regresos.partir,Regresos.partir,(rama 0).1,(rama 1).1,
      mul_add,(rama 0).2,(rama 1).2,pow_succ]
    simp only [mul_zero,add_zero,mul_one]
    have r : a%2+(a+b)%2=1 := by omega
    rcases show a%2=0 ∧ (a+b)%2=1 ∨ a%2=1 ∧ (a+b)%2=0 by omega with ⟨q,l⟩|⟨q,l⟩ <;>
      rw [q,l] <;> constructor <;> ring

def coste (m x : ℕ) := factor m x + 2*resto m x

theorem total (m a : ℕ) :
    2 * (∑ i∈range (2^m), coste m (a+i))=(m+2)*4^m := by
  obtain ⟨h,g⟩ := medias m a 1 (by decide)
  simp only [one_mul] at h g
  simp only [coste,sum_add_distrib,←mul_sum,h]
  rw [add_mul,←g]
  ring

end CorreccionMedia

#print axioms CorreccionMedia.afin
#print axioms CorreccionMedia.descomponer
#print axioms CorreccionMedia.medias
#print axioms CorreccionMedia.total
