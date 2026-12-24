import CodexBAvocetasDosHijasOTresSinSaltarAltura

/- Codex B · R929 · Avocetas. Se numeran las dos opciones del índice impar y las tres del par. Cada regla válida conserva la ventana de dos pisos. De cualquier diferencia impar sale alguna que vuelve a ser impar. -/
namespace CodexBAvocetasCincoReglasParaSeguirUnFallo
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (Collatz LlegaA1)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c x y z r n m i j k w D : ℕ} {f : Fila}

open CodexBAvocetasUnaFilaConDosEscalas (h Igual seis identidad primera intervalo inversa)

open CodexBAvocetasUnPeriodoEntreTresPisos (Periodo reduce al_par sube)

open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasElAmarreHastaVeinteVecesD (Todo)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDecision (encuentro)
variable {q : ℕ}

open CodexBAvocetasDosHijasOTresSinSaltarAltura (delta lee dos tres)
variable {e : Fin 5}
open CodexBAvocetasDosRamasRecuperanDocePisos (Cambio cambio propaga doce filas)

def Legal (x : ℕ) (e : Fin 5) :=
  if x%2=1 then e.val=0 ∨ e.val=4 else e.val=1 ∨ e.val=2 ∨ e.val=3

def mueve (D x : ℕ) (e : Fin 5) :=
  if e.val=0 then x else
  if e.val=1 then x+D else
  if e.val=2 then 3*(x/2) else
  if e.val=3 then 3*(x/2)+3*D else 3*((x+D)/2)

theorem cotas (p : 0<x) (c : x≤2*D) (o : D%2=1) (l : Legal x e) :
    0<mueve D x e ∧ mueve D x e≤2*(3*D) := by
  unfold Legal at l
  unfold mueve
  split_ifs at l ⊢ <;> omega

theorem elige (u : Respeta f) (p : 0<x) (o : D%2=1) (a : delta D x f=true) :
    ∃ e : Fin 5, Legal x e ∧ delta (3*D) (mueve D x e) f=true := by
  by_cases r : x%2=1
  · rw [dos u r o] at a
    by_cases b : delta (3*D) x f=true
    · exact ⟨0,by simp [Legal,r],b⟩
    rw [Bool.eq_false_iff.mpr b,Bool.false_xor] at a
    exact ⟨4,by simp [Legal,r],a⟩
  rw [tres u p (by omega : x%2=0)] at a
  by_cases b : delta (3*D) (x+D) f=true
  · exact ⟨1,by simp [Legal,r],b⟩
  rw [Bool.eq_false_iff.mpr b,Bool.false_xor] at a
  by_cases c : delta (3*D) (3*(x/2)) f=true
  · exact ⟨2,by simp [Legal,r],c⟩
  rw [Bool.eq_false_iff.mpr c,Bool.false_xor] at a
  exact ⟨3,by simp [Legal,r],a⟩

theorem sigue (u : Respeta f) (a : Cambio w x f) :
    ∃ e, Legal x e ∧ Cambio (w+1) (mueve (3^w) x e) f := by
  obtain ⟨p,c,r⟩ := a
  obtain ⟨e,h,l⟩ := elige u p (impar_D w) ((lee ..).mpr r)
  obtain ⟨v,b⟩ := cotas p c (impar_D _) h
  exact ⟨e,h,v,by rw [pow_succ'];exact b,by rw [pow_succ'];exact (lee ..).mp l⟩

end CodexBAvocetasCincoReglasParaSeguirUnFallo
#print axioms CodexBAvocetasCincoReglasParaSeguirUnFallo.cotas
#print axioms CodexBAvocetasCincoReglasParaSeguirUnFallo.elige
#print axioms CodexBAvocetasCincoReglasParaSeguirUnFallo.sigue
