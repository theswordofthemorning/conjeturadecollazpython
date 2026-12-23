import CodexBDieciochoImpares
import CodexBFechaDelRelevo

/- Codex B · En un punto congruente con menos uno módulo 3^26,
   toda rama procedente de W tiene al menos 25 pasos. Se desciende
   sólo en el árbol de un representante. A cada fecha se controlan
   los prefijos estrictamente altos y los restos de W módulo nueve. -/
namespace CodexBAntesDeLaCapa25
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBEncuentroDieciseis (viajero en)
open CodexBArranque (rasgo)
open CodexBPadresAltos (todas)
open CodexBDieciochoImpares (inicio)
variable {i j k d n a b y w z : ℕ}
set_option maxRecDepth 45000
set_option maxHeartbeats 90000000
set_option Elab.async false

def columna (y : ℕ) :=
  y%9=0 ∨ y%9=1 ∨ y%9=3 ∨ y%9=6 ∨ y%9=7
instance (y : ℕ) : Decidable (columna y) := by unfold columna;infer_instance
def alto : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => true
  | d+1,y,a,b => decide (2*b<a*3^(y%2)) && alto d (T y) (a*3^(y%2)) (2*b)
def excluye (i y : ℕ) := !(decide (columna y) && alto (min i 16) y 1 1)
def revisa : ℕ → ℕ → ℕ → Bool
  | 0,i,z => excluye i z
  | d+1,i,z => excluye i z && (z%3==0 ||
      (revisa d (i+1) (2*z) && (z%3 != 2 || revisa d (i+1) ((2*z-1)/3))))

def base := 3^26-1
theorem control : revisa 24 0 base=true := by decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes

theorem pasa (p : ∀ j, 0<j → j≤d → b*2^j<a*3^peso j y) :
    alto d y a b=true := by
  induction d generalizing y a b with
  | zero => rfl
  | succ d ih =>
    rw [alto,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · simpa only [peso,pow_zero,pow_one,add_zero,mul_comm b 2] using p 1 (by omega) (by omega)
    apply ih
    intro j t u
    have w := p (j+1) (by omega) (by omega)
    rw [pow_succ',peso,pow_add,←mul_assoc,←mul_assoc,mul_comm b 2] at w
    exact w

theorem mira (q : revisa d i z=true) (c : columna y)
    (t : ∀ l, 0<l → l≤min (i+j) 16 → 2^l<3^peso l y)
    (h : j≤d) (e : iterar j y=z) : False := by
  induction d generalizing i j z with
  | zero =>
    rw [show j=0 by omega,iterar] at e
    subst z
    rw [show j=0 by omega,Nat.add_zero] at t
    have g : alto (min i 16) y 1 1=true := pasa (by simpa using t)
    simp [revisa,excluye,c,g] at q
  | succ d ih =>
    rw [revisa,Bool.and_eq_true] at q
    cases j with
    | zero =>
      rw [iterar] at e
      subst z
      have g : alto (min i 16) y 1 1=true := pasa (by simpa using t)
      simp [excluye,c,g] at q
    | succ j =>
      have r : z%3≠0 := by
        rw [←e]
        have o := t 1 (by omega) (by omega)
        rw [peso,peso,add_zero] at o
        have f : y%2=1 := by
          by_contra! v
          rw [show y%2=0 by omega] at o
          norm_num at o
        have u (l : ℕ) : iterar (l+1) y%3≠0 := by
          induction l with
          | zero => rw [iterar,iterar];exact CodexBUmbralDeVentanas.impar f
          | succ l il =>
            rw [sumar,iterar,iterar]
            exact CodexBUmbralDeVentanas.conserva il
        exact u j
      have v := q.2
      simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne] at v
      obtain ⟨b,g⟩ := v.resolve_left r
      rw [show i+(j+1)=i+1+j by omega] at t
      rw [sumar,iterar,iterar,T] at e
      split at e
      · exact ih b t (by omega) (by omega)
      exact ih (g.resolve_left (by omega)) t (by omega) (by omega)

end CodexBAntesDeLaCapa25
#print axioms CodexBAntesDeLaCapa25.control
#print axioms CodexBAntesDeLaCapa25.mira
