import CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno

/- Codex B · R1703 · Avocetas. Si hay otra visita antes de la suma de los dos plazos, uno de ellos ya cabe en el intervalo y no supera la espera observada. -/
namespace CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto distinta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
variable {a b c d e f g h i j k l m n p q r s t u v w A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
variable {x y z α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso fase positiva suma veces multiplica rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica llega cambia diferente)
open CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos (producto primera segunda hay_giro)
open CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos (cota_simple bajos tope_uno tope_dos)
open CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo (Ajuste corto consigue)
open CodexBAvocetasLaFormaDeUnMovimientoAntesDeLaSumaDeLasFechas (subida bajada corta)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho superior inferior cabe)

theorem adelante (h : Intervalo α β) (z : Ancho α β a r b s)
    (t : Dentro α β i) (u : Dentro α β (i+j)) (l : j<a+b)
    (g : 3^(minimo (i+j)-minimo i)<2^j) :
    a≤j ∧ fase i*factor a r≤β := by
  obtain ⟨A,B,d,e⟩ := subida z.par l g
  have c := u.2
  rw [cambia,e] at c
  have f := (cabe h t.1 c).trans_le z.ambos
  obtain ⟨p,q⟩ := multiplica z.par
  obtain ⟨y,w⟩ := corta p q f
  rw [y,mul_zero,add_zero] at d
  exact ⟨by rw [d];exact Nat.le_mul_of_pos_right _ (by omega),
    (mul_le_mul_of_nonneg_left w ((inferior h).trans t.1).le).trans c⟩

theorem atras (h : Intervalo α β) (z : Ancho α β a r b s)
    (t : Dentro α β i) (u : Dentro α β (i+j)) (l : j<a+b)
    (g : 2^j<3^(minimo (i+j)-minimo i)) :
    b≤j ∧ α*inverso b s<fase i := by
  obtain ⟨A,B,d,e⟩ := bajada z.par l g
  have v : fase (i+j)*(inverso b s^(A+1)*factor a r^B)=fase i := by
    rw [←e,cambia,inverso,mul_inv_cancel_right₀ (positiva ..).ne']
  have f := (cabe h u.1 (v.trans_le t.2)).trans_le z.ambos
  rw [mul_comm (factor a r) (inverso b s)] at f
  obtain ⟨p,q⟩ := multiplica z.par
  obtain ⟨y,w⟩ := corta q p f
  rw [y,mul_zero,add_zero] at d
  refine ⟨by rw [d];exact Nat.le_mul_of_pos_right _ (by omega),?_⟩
  exact ((mul_lt_mul_of_pos_right u.1 (zero_lt_one.trans q)).trans_le
    (mul_le_mul_of_nonneg_left w ((inferior h).trans u.1).le)).trans_eq v

theorem antes (h : Intervalo α β) (z : Ancho α β a r b s)
    (t : Dentro α β i) (u : Dentro α β (i+j)) (p : 0<j) (l : j<a+b) :
    (a≤j ∧ fase i*factor a r≤β) ∨ (b≤j ∧ α*inverso b s<fase i) := by
  rcases lt_trichotomy (3^(minimo (i+j)-minimo i)) (2^j) with g|g|g
  · exact .inl (adelante h z t u l g)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    exact (distinta j _ g.symm).elim
  exact .inr (atras h z t u l g)

end CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos
#print axioms CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos.adelante
#print axioms CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos.atras
#print axioms CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos.antes
