import CodexBAvocetasSiempreQuedaUnaContinuacionConFallos

/- Codex B · R2112 · Avocetas. Una derrota por precio que cabe en
los tritos disponibles se transmite a toda la cola. Quedan excluidas
tales derrotas en cada punto de una casilla con fallos cofinales. -/
namespace CodexBAvocetasLaReservaExcluyeTodaDerrotaConLosTritosDisponibles
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (Huecos)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor suficiente)
open CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen (empate)

def Cabe (n d k U : ℕ) := ∃y,iterar k y=iterar d n ∧ peso k y≤peso d n+U ∧
  (2^k*3^peso d n<2^d*3^peso k y ∨ (2^k*3^peso d n=2^d*3^peso k y ∧ y<n))

variable {x d k D U : ℕ}

theorem crece (l : d≤D) (h : Cabe x d k U) (q : ℕ) :
    Mejor (x+modulo D U*q) d k := by
  obtain ⟨y,e,w,a⟩ := h
  let m := 2^(D-d)*3^U*q
  have r : modulo D U*q=2^d*m := by
    unfold m modulo
    rw [←mul_assoc (2^d),←mul_assoc,←pow_add,Nat.add_sub_of_le l]
  have v : 3^peso k y ∣ 3^peso d x*m := by
    have z : 3^peso d x*m=3^(peso d x+U)*(2^(D-d)*q) := by unfold m;rw [pow_add];ring
    rw [z]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 w) _
  obtain ⟨c,t⟩ := v
  rw [r]
  refine ⟨y+2^k*c,by rw [(alzar ..).1,(alzar ..).1,e,t],?_⟩
  rw [(alzar ..).2,(alzar ..).2]
  rcases a with b|⟨b,g⟩
  · exact .inl b
  exact .inr ⟨b,by rw [empate t b];omega⟩

theorem excluye (l : d≤D) (v : Huecos x D U) : ¬Cabe x d k U := by
  intro a
  let H := max D k
  obtain ⟨q,b,g⟩ := v (borde H+1)
  have t : q≤modulo D U*q := Nat.le_mul_of_pos_left _ (by unfold modulo;positivity)
  have u : borde H<x+modulo D U*q := by omega
  exact g k (suficiente u (le_max_left ..) (le_max_right ..)
    ⟨d,l,k,le_rfl,crece l a q⟩)

end CodexBAvocetasLaReservaExcluyeTodaDerrotaConLosTritosDisponibles
#print axioms CodexBAvocetasLaReservaExcluyeTodaDerrotaConLosTritosDisponibles.crece
#print axioms CodexBAvocetasLaReservaExcluyeTodaDerrotaConLosTritosDisponibles.excluye
