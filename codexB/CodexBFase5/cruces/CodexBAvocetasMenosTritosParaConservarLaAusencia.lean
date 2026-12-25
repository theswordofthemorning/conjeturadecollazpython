import CodexBAvocetasElLectorAceleraLaIdentidadDelPrimerPaso

/- Codex B · R2118 · Avocetas. Para trasladar una ausencia hasta K
pasos del rival bastan U tritos cuando dos elevado a K es menor
que tres elevado a U. Se deshacen los pesos reales del visitante. -/
namespace CodexBAvocetasMenosTritosParaConservarLaAusencia
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro por_esquinas)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor necesaria suficiente)
open CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen (empate deshace)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo)
open CodexBAvocetasLaReservaExcluyeTodaDerrotaConLosTritosDisponibles (Cabe)
open CodexBAvocetasLaLongitudCortaNoPuedeEsconderMasTritos (dentro)

variable {x d k D K U : ℕ}

theorem baja (l : d≤D) (q : ℕ) (v : Cabe (x+modulo D U*q) d k U) :
    Mejor x d k := by
  let m := 2^(D-d)*3^U*q
  have r : modulo D U*q=2^d*m := by
    unfold m modulo
    rw [←mul_assoc (2^d),←mul_assoc,←pow_add,Nat.add_sub_of_le l]
  rw [r] at v
  obtain ⟨y,e,w,a⟩ := v
  rw [(alzar ..).2] at w a
  have b : 3^peso k y ∣ 3^peso d x*m := by
    have z : 3^peso d x*m=3^(peso d x+U)*(2^(D-d)*q) := by unfold m;rw [pow_add];ring
    rw [z]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 w) _
  obtain ⟨c,t⟩ := b
  rw [(alzar ..).1,t] at e
  obtain ⟨u,g,f,z⟩ := deshace e
  refine ⟨u,g,?_⟩
  rw [←z]
  rcases a with h|⟨h,s⟩
  · exact .inl h
  exact .inr ⟨h,by rw [empate t h] at f;omega⟩

theorem veto (a : 2^K<3^U) (h : borde (max D K)<x)
    (v : ¬Dentro x D K) (q : ℕ) : ¬Dentro (x+modulo D U*q) D K := by
  intro p
  obtain ⟨d,l,k,t,e⟩ := (por_esquinas ..).mp p
  have f := necesaria (h.trans_le (Nat.le_add_right ..)) (l.trans (le_max_left ..))
    (t.trans (le_max_right ..)) e
  have b : 2^k<2^d*3^U := ((Nat.pow_le_pow_right (by decide) t).trans_lt a).trans_le
    (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨j,r,g⟩ := dentro f b
  exact v (suficiente h (le_max_left ..) (le_max_right ..)
    ⟨d,l,j,r.trans t,baja l q g⟩)

end CodexBAvocetasMenosTritosParaConservarLaAusencia
#print axioms CodexBAvocetasMenosTritosParaConservarLaAusencia.baja
#print axioms CodexBAvocetasMenosTritosParaConservarLaAusencia.veto
