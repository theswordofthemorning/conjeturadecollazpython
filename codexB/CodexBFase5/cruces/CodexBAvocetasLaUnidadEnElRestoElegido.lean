import CodexBAvocetasElPlazoDeLaProgresion

/- Codex B · R991 · Avocetas. Sea P la potencia de tres del prefijo. Con menos de 6P duplicaciones cualquier unidad se escribe como 9r menos 1 con r en la progresión elegida. -/
namespace CodexBAvocetasLaUnidadEnElRestoElegido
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
def Codigo (a l x e r : ℕ) :=
  e<6*3^l ∧ 0<r ∧ 9*r=2^e*x+1 ∧ r≡a [MOD 3^l]

theorem factor (p : x%3≠0) (q : y%3≠0) (k : ℕ) :
    ∃ i<largo k, 2^i*x≡y [MOD 3^(k+1)] := by
  obtain ⟨a,v,t⟩ := potencia q k
  obtain ⟨b,u,h⟩ := potencia p k
  let n := a+largo k-b
  have s : 2^n*x≡y [MOD 3^(k+1)] := by
    apply (h.symm.mul_left _).trans
    rw [←pow_add 2 n b,show n+b=a+largo k by unfold n;omega,pow_add 2 a (largo k)]
    exact ((periodo k).mul_left (2^a)).trans (by rw [mul_one];exact t)
  exact ⟨n%largo k,Nat.mod_lt _ (show 0<largo k by unfold largo;positivity),
    ((recorta n k).mul_right _).trans s⟩

theorem existe (p : x%3≠0) (v : 0<a) (l : ℕ) : ∃ e r, Codigo a l x e r := by
  obtain ⟨e,b,h⟩ := factor p (by omega : (9*a-1)%3≠0) (l+1)
  have t := h.add_right 1
  rw [show 9*a-1+1=9*a by omega,show 3^(l+1+1)=9*3^l by rw [pow_succ',pow_succ'];ring] at t
  have d : 9∣2^e*x+1 := Nat.modEq_zero_iff_dvd.mp
    ((t.of_mul_right _).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨r,z⟩ := d
  rw [z] at t
  unfold largo at b
  rw [pow_succ] at b
  exact ⟨e,r,by omega,by omega,z.symm,Nat.ModEq.mul_left_cancel' (by decide) t⟩

theorem valor (u : Respeta f) (p : Codigo a l x e r) : h f r=f x := by
  rw [salida u p.2.1,p.2.2.1,Nat.add_sub_cancel,doble u]

end CodexBAvocetasLaUnidadEnElRestoElegido
#print axioms CodexBAvocetasLaUnidadEnElRestoElegido.factor
#print axioms CodexBAvocetasLaUnidadEnElRestoElegido.existe
#print axioms CodexBAvocetasLaUnidadEnElRestoElegido.valor
