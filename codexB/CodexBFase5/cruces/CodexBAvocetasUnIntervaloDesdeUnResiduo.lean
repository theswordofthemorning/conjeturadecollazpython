import CodexBAvocetasLaUnidadEnElRestoElegido

/- Codex B · R992 · Avocetas. Si la lista del prefijo P tiene plazo para la primera pareja, todo positivo x con 2 elevado a 6P por x menor que 27D llega a 1. -/
namespace CodexBAvocetasUnIntervaloDesdeUnResiduo
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad seis)
open CodexBAvocetasUnaExcepcionFijaDePrueba (salida)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBVentanaTernaria (largo periodo potencia recorta)
open CodexBAvocetasLosVerticesDelArbol (Vertices)
open CodexBAvocetasElPlazoDeLaProgresion (fuerza destino)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasUnTestEnUnSoloResto (prueba lee reduce)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (LlegaA1 Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d e r i j k l m n B D w s t q P : ℕ} {f g : Fila}
open CodexBAvocetasLaUnidadEnElRestoElegido (Codigo factor existe valor)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
theorem unidad (u : Respeta f) (p : 0<x) : ∃ y, y%3≠0 ∧ y≤2*x ∧ f x=f y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases b : x%2=0
    · obtain ⟨y,r,v,s⟩ := ih (x/2) (by omega) (by omega)
      exact ⟨y,r,by omega,(par u b).trans s⟩
    exact ⟨(3*x+1)/2,by omega,by omega,impar u (by omega)⟩

theorem bajo (d : 0<l) (p : a%3≠0) (u : Codigo a l y e r)
    (v : y≤2*x) (c : 2^(6*3^l)*x<27*D) : r<3*D := by
  have b : 2^e*y≤2^(6*3^l)*x := by
    apply (Nat.mul_le_mul_left _ v).trans
    rw [←mul_assoc,←pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) u.1)
  have t : r%3=a%3 := u.2.2.2.of_dvd (dvd_pow_self 3 d.ne')
  have z := u.2.2.1
  omega

theorem representa (u : Respeta f) (d : 0<l) (p : a%3≠0) (v : 0<x)
    (c : 2^(6*3^l)*x<27*D) :
    ∃ r<3*D, r≡a [MOD 3^l] ∧ f x=h f r := by
  obtain ⟨y,t,h,g⟩ := unidad u v
  obtain ⟨e,r,b⟩ := existe t (by omega : 0<a) l
  exact ⟨r,bajo d p b h c,b.2.2.2,g.trans (valor u b).symm⟩

theorem intervalo (d : 0<l) (p : a%3≠0) (b : prueba pareja a l t q=true)
    (v : 0<x) (c : 2^(6*3^l)*x<27*3^(l+t)) : LlegaA1 x := by
  have u : Respeta (marca 1) := conserva 1
  have l₁ := Nat.mul_le_mul_left (2^(6*3^l)) v
  obtain ⟨y,i,m,r⟩ := representa u d p v c
  obtain ⟨z,j,n,h⟩ := representa u d p (by decide : 0<1) (l₁.trans_lt c)
  exact (clase x).mp (r.trans ((fuerza d p b u _ i m _ j n).trans h.symm))

end CodexBAvocetasUnIntervaloDesdeUnResiduo
#print axioms CodexBAvocetasUnIntervaloDesdeUnResiduo.unidad
#print axioms CodexBAvocetasUnIntervaloDesdeUnResiduo.bajo
#print axioms CodexBAvocetasUnIntervaloDesdeUnResiduo.representa
#print axioms CodexBAvocetasUnIntervaloDesdeUnResiduo.intervalo
