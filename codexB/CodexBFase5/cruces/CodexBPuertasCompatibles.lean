import CodexBRestosDeEntrada

/- Codex B · Sólo cinco cabeceras binarias de la lista de salida
   pueden coincidir con una de las cinco puertas de 28. Una de ellas
   obligaría a que el paso 16 fuese múltiplo de tres. -/
namespace CodexBPuertasCompatibles
open Salidas Reinicios CodexBArranque CodexBCuentaCatorce CodexBRestosDeEntrada
open CodexBDosExcepciones CodexBNudoCorto CodexBCincoPuertas
open CodexBNudoDeV (En origen cuatro)
open CodexBUltimoBrazo

def compatibilidad (m w : ℕ) :=
    (w%6561=5536 → w%19683≠12097 → m%65536=33279) ∧
    (w%6561=1948 → iterar 2 m%4096=1215) ∧
    (w%6561=4357 → iterar 2 m%4096=2719) ∧
    w%6561≠3178 ∧ (w%6561=3127 → iterar 2 m%4096=1951)
instance (m w : ℕ) : Decidable (compatibilidad m w) := by unfold compatibilidad;infer_instance

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 55000 in
theorem prueba : fuente.all (fun m=>decide (compatibilidad m (iterar 14 m)))=true :=
  by decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes fuente
variable {r s m x y z : ℕ}

theorem unidad (p : En r x) : iterar 16 x%3≠0 := by
  have u (n d : ℕ) (e : n%3≠0) : iterar d n%3≠0 := by
    induction d generalizing n with
    | zero => rwa [iterar]
    | succ d ih =>
      rw [iterar]
      apply ih
      rw [T];split <;> omega
  rw [show 16=15+1 by decide,iterar]
  exact u _ _ (by have := cuatro p;rw [T,ite_eq_right (by omega)];omega)

theorem puertas (h : Nudo r s x z) (a : Cita m s 14 y z) :
    iterar 2 y%4096=puerta s ∨ (puerta s=3455 ∧ y%65536=33279) := by
  have g := CodexBIntermedioNecesario.necesario a
  have p : compatibilidad m (iterar 14 m) :=
    of_decide_eq_true (List.all_eq_true.mp prueba _ (sube a.1.1 g))
  obtain ⟨j,k,e⟩ := clave h
  have f := traslado a.1 (by have := g.1;omega)
  rw [a.2.2,e] at f
  have b := unidad h.1
  have u := a.1.2
  rw [k] at b
  rcases p with ⟨p0,p1,p3,p6,p7⟩
  by_cases l : puerta s=3455
  · rw [l,show iterar 12 3455=5536 by decide +kernel] at f
    rw [l] at b
    have w := p0 (by omega) (by omega)
    exact Or.inr ⟨l,by omega⟩
  left
  apply CodexBDoceIntermedios.dos a.1
  have t : puerta s=1215 ∨ puerta s=2719 ∨ puerta s=1983 ∨ puerta s=1951 := by
    rw [puerta] at l ⊢;split_ifs at l ⊢ <;> omega
  rcases t with t|t|t|t
  · rw [t,show iterar 12 1215=1948 by decide +kernel] at f
    exact (p1 (by omega)).trans t.symm
  · rw [t,show iterar 12 2719=4357 by decide +kernel] at f
    exact (p3 (by omega)).trans t.symm
  · rw [t,show iterar 12 1983=3178 by decide +kernel] at f
    omega
  rw [t,show iterar 12 1951=3127 by decide +kernel] at f
  exact (p7 (by omega)).trans t.symm

end CodexBPuertasCompatibles
#print axioms CodexBPuertasCompatibles.prueba
#print axioms CodexBPuertasCompatibles.unidad
#print axioms CodexBPuertasCompatibles.puertas
