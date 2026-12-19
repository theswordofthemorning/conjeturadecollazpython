import FusionTerna
import BloquesBits
import Cruce

/-!
  Una decisión sobre una sola palabra baja vale para la progresión entera.
  Se conservan los índices, los recuentos y el representante de la clase.
-/
namespace TresPistas
open Fuse Fuse.Linear Salidas Auditoria
open scoped Classical
variable {m k x y : ℕ} {p q r : Pt}

def juntas (k x : ℕ) (p q : Pt) := walk k x p=walk k x q

def sinPar (p q r : Pt) (k x : ℕ) :=
  ¬juntas k x p q ∧ ¬juntas k x q r ∧ ¬juntas k x r p

theorem palabra (he : juntas k x p q) (h : y%2^k=x%2^k) :
    iterar k (lift p y) = iterar k (lift q y) ∧
    p.1 + Reinicios.peso k (lift p y) = q.1 + Reinicios.peso k (lift q y) := by
  have hr := Nat.mod_lt y (by positivity : (0:ℕ)<2^k)
  have hp := Parejas.leer (y/2^k) hr p
  have hq := Parejas.leer (y/2^k) hr q
  have e : walk k (y%2^k) p=walk k (y%2^k) q := by
    rw [h,mismo_resto,mismo_resto]
    exact he
  simp only [Nat.mod_add_div,e] at hp hq
  exact ⟨hp.1.trans hq.1.symm,hp.2.trans hq.2.symm⟩

theorem reunion (he : juntas k x p q) :
    SeUnen collatz (lift p x) (lift q x) :=
  Raices.identicos.mp (QuinceMenos.encuentro (palabra he rfl).1)

theorem ternas (hm : 0<m) (p q r : Pt) :
    Summable (costeQ (fun x => sinPar p q r (plazo m x) x)) := by
  let g (k i : ℕ) := if walk k i p ≠ walk k i q ∧ walk k i q ≠ walk k i r ∧
      walk k i r ≠ walk k i p then (1:ℝ) else 0
  refine transferencia (g:=g) ?_ ?_ ?_ (media_finita p q r) hm
  · intro k n j
    simp only [g,periodo]
  · intro k j
    unfold g
    split <;> norm_num
  · intro k j h
    simp only [g,ite_eq_left (show walk k j p ≠ walk k j q ∧ walk k j q ≠ walk k j r ∧
      walk k j r ≠ walk k j p from h),le_refl]

def Familia (k x : ℕ) (p q : Pt) :=
  ∀ b : ℕ, let y := x%2^k + 2^k*b
           iterar k (lift p y) = iterar k (lift q y) ∧
             p.1 + Reinicios.peso k (lift p y) = q.1 + Reinicios.peso k (lift q y)

theorem certifica (he : juntas k x p q) : Familia k x p q := by
  intro b
  refine palabra he ?_
  simp

theorem familias (hm : 0<m) (p q r : Pt) :
    Summable (costeQ (fun x =>
      ¬(Familia (plazo m x) x p q ∨ Familia (plazo m x) x q r ∨
        Familia (plazo m x) x r p))) := by
  refine suma_subconjunto ?_ (ternas hm p q r)
  intro x h
  exact ⟨fun e => h (.inl (certifica e)),fun e => h (.inr (.inl (certifica e))),
    fun e => h (.inr (.inr (certifica e)))⟩

def Vecinos (k x a b : ℕ) :=
  ∀ t : ℕ, let n := x%2^k + 2^k*t
           iterar k (n+a) = iterar k (n+b) ∧
             Reinicios.peso k (n+a) = Reinicios.peso k (n+b)

theorem consecutivas (hm : 0<m) (a b c : ℕ) :
    Summable (costeQ (fun x =>
      ¬(Vecinos (plazo m x) x a b ∨ Vecinos (plazo m x) x b c ∨
        Vecinos (plazo m x) x c a))) := by
  have e (n j : ℕ) : lift (0,j) n = n+j := by simp [lift,add_comm]
  simpa only [Familia,Vecinos,e,zero_add] using familias hm (0,a) (0,b) (0,c)

#print axioms palabra
#print axioms reunion
#print axioms ternas
#print axioms certifica
#print axioms familias
#print axioms consecutivas
end TresPistas
