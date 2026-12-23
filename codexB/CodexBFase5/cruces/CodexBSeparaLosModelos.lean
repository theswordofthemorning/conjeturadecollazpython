import CodexBCaminoNoVacio

/- Codex B · Sólo quedan la competencia inmediata y la posibilidad
   de tomar un prefijo vacío. En cada caso hay una inclusión que
   es estricta. Ningún par de modelos admite una traslación. -/
namespace CodexBSeparaLosModelos
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBPatronPropio CodexBCortesPorPadre
open CodexBSeparaLosTrece CodexBInclusionPeriodica CodexBCaminoNoVacio
open CodexBCuatroDescartes CodexBSeisSalidas CodexBTablaDePatrones
open CodexBNudoDeV (dentro)
open CodexBCambiaTresSiete (Parecidas)
open CodexBCuentaCatorce (emite)
open CodexBRecuperaLaEntrada (inversa)
variable {r s d : ℕ}

def Ventaja (r s : ℕ) := ¬especial s ∧
    (((r=308863 ∨ r=112255) ∧ (entrada r ↔ entrada s)) ∨
      (¬emite s ∧ entrada r ∧ ¬entrada s))
instance (r s : ℕ) : Decidable (Ventaja r s) := by unfold Ventaja;infer_instance

def Separa (r s : ℕ) := periodo r=periodo s → Parecidas (r%9) (s%9) →
    r=s ∨ (opuesto r ∧ opuesto s) ∨ (peso 16 r=11 ∧ peso 16 s=11 ∧
      ((emite r ↔ emite s) → Ventaja r s ∨ Ventaja s r))
instance (r s : ℕ) : Decidable (Separa r s) := by unfold Separa Parecidas;infer_instance

set_option maxRecDepth 60000 in
set_option maxHeartbeats 200000000 in
theorem tabla : modelos.all (fun r=>modelos.all (fun s=>decide (Separa r s)))=true :=
  by decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes modelos

theorem excluye (p : Padre r) (q : Padre s) (l : peso 16 r=11) (v : peso 16 s=11)
    (a : Identicos r s d) (w : Ventaja r s) : False := by
  obtain ⟨g,c⟩ := w
  have i : Admite r ↔ entrada r := CodexBDoscientosCincuenta.criterio p l
  have j : Admite s ↔ entrada s := CodexBDoscientosCincuenta.criterio q v
  rcases c with ⟨f,h⟩|⟨u,k,n⟩
  · exact CodexBDosEspeciales.excluye p q l v a g
      ⟨by rw [l,v],CodexBEmisorObligado.igual p q l v a,(i.trans h).trans j.symm⟩ f
  have b := mt j.mp n
  have pasa_largo (t m : ℕ) (e : iterar 16 (P r t) ≡ iterar 16 (P s m) [MOD 2^98])
      (x : Camino (P s m)) : ConPaso (P r t) :=
    copia_paso (dentro p _) e.symm (primer (dentro q _) u b x)
  obtain ⟨d',z,h⟩ := alinea p q l v a g (fun t m e x=>
    camino (dentro p _) l (pasa_largo t m e x))
  obtain ⟨t,x,y⟩ := caso p (i.mpr k)
  exact y (pasa_largo _ _ (z _) (CodexBEmisorObligado.camino (dentro q _) v g
    ((pasa p q h).mp x)))

theorem unicos (a : r∈modelos) (b : s∈modelos) (h : Identicos r s d) : r=s := by
  have p := padre a
  have q := padre b
  have v := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tabla _ a) _ b)
  rcases v (CodexBRecuperaLaEntrada.igual p q h) (CodexBFijaLasClaves.clase p q h)
      with e|⟨j,k⟩|⟨i,j,u⟩
  · exact e
  · exact distintos a b h j k
  rcases u (CodexBEmisorObligado.igual p q i j h) with f|f
  · exact (excluye p q i j h f).elim
  obtain ⟨_,w⟩ := inversa q h
  exact (excluye q p j i w f).elim

end CodexBSeparaLosModelos
#print axioms CodexBSeparaLosModelos.tabla
#print axioms CodexBSeparaLosModelos.excluye
#print axioms CodexBSeparaLosModelos.unicos
