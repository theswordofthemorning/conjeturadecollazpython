import CodexBAscensosIndependientes
import CodexBEntradaPorCapa

/- Codex B · En una V cercana a dos primeras cimas, las partes
   principales se pueden comparar sin los términos constantes. -/
namespace CodexBCotasDesdeLaCima
open Salidas (iterar T sumar)
open Reinicios (peso)
open CodexBPrimerAscenso (Pico solo sube)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBPalabrasPositivas (Palabra formula)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y m c i j L r A : ℕ}
set_option maxHeartbeats 2000000

structure Raiz (x m c : ℕ) : Prop where
  datos : x+1=2^m*c
  impar : c%2=1
  tres : c%3≠0

theorem extrae (v : viajero x) (p : Pico x m) : ∃ c, Raiz x m c := by
  obtain ⟨k,c,b,a⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x+1≠0)
  have g := grande v
  have u : c%2=1 := Nat.odd_iff.mp b
  have t := solo p (sube a u (by omega)).1
  have r := CodexBEntradaPorCapa.resto v
  subst k
  refine ⟨c,a,u,?_⟩
  intro h
  have e := congrArg (fun z=>z%3) a
  simp only [Nat.mul_mod (_^_) c 3,h,mul_zero,Nat.zero_mod] at e
  omega

theorem palabra (p : Palabra i r A) : A+2^i≤3^i := by
  induction p with
  | cero => decide
  | @par i r A _ h => rw [pow_succ,pow_succ];omega
  | @impar i r A _ h => rw [pow_succ,pow_succ];omega

theorem escala (p : i≤L) : 2^(L-i)*3^i≤3^L := by
  have h := Nat.mul_le_mul_right (3^i) (Nat.pow_le_pow_left (by decide : 2≤3) (L-i))
  rwa [←pow_add,Nat.sub_add_cancel p] at h

theorem constantes (e : y%2=0) (l : 0<L) (p : i≤L) :
    ∃ A, 2^L*iterar i y=2^(L-i)*3^peso i y*y+A ∧
    3*(A+2^L)≤2*3^L ∧ 3*(2^(L-i)*3^peso i y)<3^L+3*2^L := by
  cases i with
  | zero =>
    refine ⟨0,by simp [peso,iterar],?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤L from l)
    have u := Nat.pow_le_pow_left (by decide : 2≤3) k
    have : 0<3^k := by positivity
    rw [Nat.sub_zero,peso,pow_zero,mul_one,pow_add 2,pow_add 3,pow_one,pow_one]
    omega
  | succ i =>
    obtain ⟨A,t,v⟩ := formula i (T y)
    have u := palabra t
    have b : 2*T y=y := by rw [T,ite_eq_left e];omega
    have q : peso (i+1) y=peso i (T y) := by rw [peso,e,zero_add]
    have h : 2^(i+1)*iterar (i+1) y=3^peso (i+1) y*y+2*A := by
      rw [q,iterar,pow_succ',mul_assoc,←v,mul_add,mul_left_comm 2 (3^_),b]
    let D := 2^(L-(i+1))
    have w : D*2^(i+1)=2^L := by unfold D;rw [←pow_add,Nat.sub_add_cancel p]
    have a : 3*(D*3^i)≤3^L := by
      have s := escala p
      rw [pow_succ' 3,mul_left_comm] at s
      exact s
    refine ⟨D*(2*A),?_,?_,?_⟩
    · rw [←w,mul_assoc D,h,mul_add,←mul_assoc]
    · have v₁ := Nat.mul_le_mul_left D (Nat.mul_le_mul_left 2 u)
      rw [mul_add,mul_add,←pow_succ',w,mul_left_comm D 2 (3^i)] at v₁
      omega
    rw [q]
    have g := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right (by decide : 0<3) (CodexBTrazo.cota i (T y))))
    exact (g.trans a).trans_lt (by have : 0<2^L := by positivity
                                   omega)

end CodexBCotasDesdeLaCima
#print axioms CodexBCotasDesdeLaCima.extrae
#print axioms CodexBCotasDesdeLaCima.palabra
#print axioms CodexBCotasDesdeLaCima.escala
#print axioms CodexBCotasDesdeLaCima.constantes
