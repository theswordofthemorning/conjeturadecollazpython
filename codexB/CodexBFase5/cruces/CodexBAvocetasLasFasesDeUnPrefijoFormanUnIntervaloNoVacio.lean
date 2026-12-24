import CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino

/- Codex B · R1908 · Avocetas. El extremo derecho está excluido. Un perfil de cualquier fase del intervalo se reproduce en largos arbitrariamente altos de la rama inversa. -/
namespace CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa activa iguala)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (entra)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior resta bajo orden perfil Extremo)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (retrocede desde preparados)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo divide)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (SinAtajo ConAtajo)
open CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival (anterior presion reloj filtra)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja limites entra_en_franja parte coincide)
open CodexBAvocetasDosPasosFijanElRestoDeLaGuia (pesos paridades recorte)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela impar_primero recorta iguala_pesos traslada)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (mas_peso diferencia intervalo distancia inicial)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla en_el_reloj hay_primer_caso suficiente)

open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo)
open CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial (frecuente)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (tres_fases)

theorem cuando (a : escala L<3/2) : Activa (L+1) := by
  rw [escala,factor,div_lt_div_iff₀ (by positivity) (by norm_num),mul_comm (3:ℚ)] at a
  have t : 2^L*2<3^inferior L*3 := by exact_mod_cast a
  have z := (bajo L).1
  exact (activa (z:=inferior L+1) (by rw [pow_succ,pow_succ];omega)
    (by rw [pow_succ,pow_succ];omega)).1

theorem separacion (t : peso i n<peso i x) : 3*inversa i x≤ inversa i n := by
  rw [inversa,inversa,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have v := pow_le_pow_right₀ (show (1:ℚ)≤3 by norm_num) t
  rw [pow_succ] at v
  linarith only [mul_le_mul_of_nonneg_left v (show (0:ℚ)≤2^i by positivity)]

theorem unica (h : Franja α L n) (z : Franja α M x) (t : i≤L) (v : i≤M) :
    peso i n=peso i x := by
  rcases lt_trichotomy (peso i n) (peso i x) with a|a|a
  · exact False.elim ((z.2.2 _ v).2.not_ge ((separacion a).trans (h.2.2 _ t).1))
  · exact a
  exact False.elim ((h.2.2 _ t).2.not_ge ((separacion a).trans (z.2.2 _ v).1))

theorem quedan (h : Franja α L n) :
    ∃β : ℚ,α<β ∧ β<3/2 ∧ ∀γ,α≤γ → γ≤β → Franja γ L n := by
  induction L with
  | zero =>
    refine ⟨(α+3/2)/2,by linarith [h.2.1],by linarith [h.2.1],fun γ t z=>
      ⟨h.1.trans t,by linarith [h.2.1],fun i u=>?_⟩⟩
    refine ⟨(h.2.2 _ u).1.trans t,?_⟩
    rw [show i=0 by omega,inversa,peso]
    norm_num
    linarith [h.2.1]
  | succ L ih =>
    obtain ⟨β,t,r,q⟩ := ih ⟨h.1,h.2.1,fun _ z=>h.2.2 _ (by omega)⟩
    have p := (h.2.2 _ le_rfl).2
    refine ⟨min β ((α+3*inversa (L+1) n)/2),lt_min t (by linarith),
      lt_of_le_of_lt (min_le_left ..) r,fun γ u b=>?_⟩
    obtain ⟨b,c⟩ := le_min_iff.mp b
    have w := q _ u b
    refine ⟨w.1,w.2.1,fun i l=>?_⟩
    rcases l.eq_or_lt with rfl|l
    · exact ⟨(h.2.2 _ le_rfl).1.trans u,by linarith⟩
    exact w.2.2 _ (Nat.le_of_lt_succ l)

theorem muchas (h : Franja α L n) :
    ∃B>0,∀m,∃M,m≤M ∧ M<m+B ∧ Activa (M+1) ∧ Franja (escala M) L n := by
  obtain ⟨β,t,z,w⟩ := quedan h
  obtain ⟨B,a,b⟩ := frecuente (show Intervalo (α/3) (β/3) from
    ⟨by linarith [h.1],by linarith,by linarith⟩)
  refine ⟨B+1,by omega,fun m=>?_⟩
  obtain ⟨M,u,v,c,d⟩ := b (m+1)
  have r : escala M=3*fase M := tres_fases (by omega)
  have q := w (escala M) (by linarith) (by linarith)
  exact ⟨M,by omega,by omega,cuando q.2.1,q⟩

end CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio
#print axioms CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio.cuando
#print axioms CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio.separacion
#print axioms CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio.unica
#print axioms CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio.quedan
#print axioms CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio.muchas
