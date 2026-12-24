import CodexBAvocetasHuecoExponencial

/- Codex B · R696 · Avocetas. Basta mirar la trayectoria original hasta el primer plazo H para decidir el plazo de cualquier copia. Se incluyen visitas cíclicas y múltiplos directos. -/
namespace CodexBAvocetasPlazoDeCualquierCopia
open Salidas (iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (antes despues formula conserva amplia)
open CodexBAvocetasCorte (Primero)
attribute [local irreducible] Salidas.T Salidas.iterar

def Directa (q x y : ℕ) := ∃ k≤q, 2^k*x=y ∨ 2^k*y=x
def Salto (H x y h k : ℕ) := h<H ∧ 0<k ∧ iterar h y=2^k*x
def Cabe (H x y r q : ℕ) := ∃ h k, Salto H x y h k ∧ h+max r k≤q

variable {r q x y H h k : ℕ}

theorem proyecta (t : Cita q (2^r*x) (2^r*y)) : Cita q x y := by
  obtain ⟨i,g,j,f,e⟩ := t
  have a := CodexBEncuentroDieciseis.continua e r
  rw [add_comm i,add_comm j,despues,despues] at a
  exact ⟨i,g,j,f,a⟩

theorem sucesion (u : k≤q) (e : 2^k*x=y) (r : ℕ) : Cita q (2^r*x) (2^r*y) := by
  rw [←e,mul_left_comm]
  exact ⟨0,by omega,k,u,by rw [iterar,(CodexBDelCocienteAUnaFilaDeViajeros.dobles ..).1]⟩

theorem cambia (t : Cita q x y) : Cita q y x := by
  obtain ⟨i,u,j,v,e⟩ := t
  exact ⟨j,v,i,u,e.symm⟩

theorem hasta (a : q≤r) (t : Cita q (2^r*x) (2^r*y)) : Directa q x y := by
  obtain ⟨i,u,j,v,e⟩ := t
  rw [antes (u.trans a),antes (v.trans a)] at e
  rcases le_total (r-i) (r-j) with f|f
  · obtain ⟨k,m⟩ := Nat.exists_eq_add_of_le f
    rw [m,pow_add,mul_assoc] at e
    exact ⟨k,by omega,Or.inr (Nat.eq_of_mul_eq_mul_left (by positivity) e.symm)⟩
  obtain ⟨k,m⟩ := Nat.exists_eq_add_of_le f
  rw [m,pow_add,mul_assoc] at e
  exact ⟨k,by omega,Or.inl (Nat.eq_of_mul_eq_mul_left (by positivity) e)⟩

theorem alcanza (f : iterar h y=2^k*x) (t : h+max r k≤q) : Cita q (2^r*x) (2^r*y) := by
  rcases le_total k r with g|g
  · exact ⟨r-k,by omega,r+h,by omega,by rw [antes (by omega),despues,Nat.sub_sub_self g,f]⟩
  refine ⟨0,by omega,r+h+(k-r),by omega,?_⟩
  rw [sumar,despues,f,iterar,antes (by omega),Nat.sub_sub_self g]

theorem regla (p : Primero H x y) (r q : ℕ) :
    Cita q (2^r*x) (2^r*y) ↔
    Directa q x y ∨ r+H≤q ∨ Cabe H x y r q ∨ Cabe H y x r q := by
  constructor
  · intro b
    rcases le_total q r with f|f
    · exact Or.inl (hasta f b)
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le f
    by_cases l : H≤s
    · exact Or.inr (Or.inl (by omega))
    right;right
    rcases (formula ..).mp b with t|⟨k,u,v,t⟩|⟨k,u,v,t⟩
    · exact False.elim (p.2 s (by omega) t)
    · exact Or.inl ⟨s,k,⟨by omega,u,t.symm⟩,by omega⟩
    exact Or.inr ⟨s,k,⟨by omega,u,t.symm⟩,by omega⟩
  rintro (⟨k,u,t|t⟩|a|⟨h,k,b,t⟩|⟨h,k,b,t⟩)
  · exact sucesion u t r
  · exact cambia (sucesion u t r)
  · exact amplia (conserva p.1 r) a
  · exact alcanza b.2.2 t
  exact cambia (alcanza b.2.2 t)

end CodexBAvocetasPlazoDeCualquierCopia
#print axioms CodexBAvocetasPlazoDeCualquierCopia.proyecta
#print axioms CodexBAvocetasPlazoDeCualquierCopia.sucesion
#print axioms CodexBAvocetasPlazoDeCualquierCopia.cambia
#print axioms CodexBAvocetasPlazoDeCualquierCopia.hasta
#print axioms CodexBAvocetasPlazoDeCualquierCopia.alcanza
#print axioms CodexBAvocetasPlazoDeCualquierCopia.regla
