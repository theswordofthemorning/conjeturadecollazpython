import CodexBAvocetasLosTresPesosDelFiltro

/- Codex B · R784 · Avocetas. Condiciones enteras necesarias para ambas reuniones, sin división por una pendiente ni por el determinante. -/
namespace CodexBAvocetasElFiltroDelDeterminante
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasRestosDeUnaRecta (resto cotas)
open CodexBAvocetasElIntervaloDeUnaPalabra (cima tope)
open CodexBAvocetasEliminarLaEntrada (primero intervalo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {x C n t p q r s : ℕ}

theorem filtro (l : t≤n) (g : iterar n (x+C*p)=x+C*q)
    (h : iterar n (x+C*r)=iterar t (x+C*s)) :
    let a := peso n (x+C*p)
    let b := peso n (x+C*r)
    let v := peso t (x+C*s)
    let D := (3:ℤ)^a-2^n
    let A := (2:ℤ)^n*q-3^a*p
    let V := (2:ℤ)^(n-t)*3^v
    let U := (3:ℤ)^b-V
    let B := V*s-3^b*r
    let M := cima n a
    let H := cima n b
    let G := 2^(n-t)*cima t v
    (C:ℤ)*A-M≤D*x ∧ D*x≤C*A ∧
    (C:ℤ)*(A*U-D*B)≤max 0 (U*M)+max (D*G) (-D*H) ∧
    -(C:ℤ)*(A*U-D*B)≤max 0 (-U*M)+max (-D*G) (D*H) := by
  dsimp only
  have e : ((3:ℤ)^peso n (x+C*p)-2^n)*x=
      C*((2:ℤ)^n*q-3^peso n (x+C*p)*p)-resto n (x+C*p) := by
    rw [resto,g]
    push_cast
    ring
  have f : ((3:ℤ)^peso n (x+C*r)-2^(n-t)*3^peso t (x+C*s))*x=
      C*((2:ℤ)^(n-t)*3^peso t (x+C*s)*s-3^peso n (x+C*r)*r)+
      2^(n-t)*resto t (x+C*s)-resto n (x+C*r) := by
    rw [resto,resto,h]
    push_cast
    have b : (2:ℤ)^n=2^(n-t)*2^t := by rw [←pow_add,Nat.sub_add_cancel l]
    rw [b]
    ring
  have d := (cotas n (x+C*p)).2.2.1
  have u := tope n (x+C*p)
  obtain ⟨a,b⟩ := primero e d u
  exact ⟨a,b,intervalo e f d u (cotas ..).2.2.1 (tope ..)
    (mul_nonneg (by positivity) (cotas ..).2.2.1)
    (mul_le_mul_of_nonneg_left (tope ..) (by positivity))⟩

end CodexBAvocetasElFiltroDelDeterminante
#print axioms CodexBAvocetasElFiltroDelDeterminante.filtro
