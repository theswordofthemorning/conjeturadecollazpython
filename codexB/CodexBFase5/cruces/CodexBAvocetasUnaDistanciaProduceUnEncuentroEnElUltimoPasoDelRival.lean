import CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta

/- Codex B · R1953 · Avocetas. La fase de un caso positivo fija el retraso y sitúa el encuentro en el reloj rival H exacto en cualquier representante suficientemente alto de la guía por ambos lados. -/
namespace CodexBAvocetasUnaDistanciaProduceUnEncuentroEnElUltimoPasoDelRival
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen (orden)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (entra)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo perfil Extremo)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (preparados retrocede)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta firme)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja)
open CodexBAvocetasDosPasosFijanElRestoDeLaGuia (recorte)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela iguala_pesos)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (cuando)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (representada)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta (prolonga)
open CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes (fuerza)
open CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna (Dos)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta (peso_del_corte fase_del_corte ancla)

theorem mismo_perfil (a : Activa (i+1)) (p : Extremo (i+2) n)
    (v : Ras d n) (w : Franja (escala i) L u) (t : L≤ i+d) (h : Junta L u j) :
    ∃z,z%3=1 ∧ iterar i z=n ∧ peso i z=inferior i ∧ Junta (i+d) z j := by
  obtain ⟨z,r,e,b⟩ := recorte a p
  have f := (prolonga b e v a).1
  exact ⟨z,r,e,iguala_pesos b,CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto.extiende ((misma w f t).mp h) t⟩

theorem coloca (a : Activa (i+1)) (t : j%3=1)
    (b : z%3=1) (e : iterar i z=n) (p : peso i z=inferior i)
    (r : Junta (i+d) z j) :
    ∃x,iterar (i+d+1) x=iterar d n ∧
      peso (i+d+1) x=minimo (i+1)+peso d n ∧ T x=z+j := by
  obtain ⟨x,u,v⟩ := entra (show (z+j)%3=2 by omega)
  exact ⟨x,by rw [iterar,v,←r.1,sumar,e],
    by rw [peso,u,v,←r.2,suma,e,p,preparados a];omega,v⟩

theorem encuentro (a : Activa (i+1)) (p : Extremo (i+2) n)
    (v : Ras d n) (w : Franja (escala i) L u) (t : L≤ i+d)
    (h : Junta L u j) (b : j%3=1) (g : borde (i+d+1)<n) :
    Cita n d (i+d+1) := by
  obtain ⟨z,r,e,q,f⟩ := mismo_perfil a p v w t h
  obtain ⟨x,c,l,_⟩ := coloca a b r e q f
  refine ⟨x,?_,c⟩
  by_contra! y
  have zt := orden g (by omega) le_rfl (firme v) le_rfl y c
  have s := (piso (i+1)).lt_of_ne (distinta i _)
  have u := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left s
    (show 0<2^d by positivity)) (show 0<3^peso d n by positivity)
  rw [l,pow_add 3,show i+d+1=d+(i+1) by omega,pow_add 2 d (i+1),←mul_assoc (2^d)] at zt
  exact u.not_ge zt

end CodexBAvocetasUnaDistanciaProduceUnEncuentroEnElUltimoPasoDelRival
#print axioms CodexBAvocetasUnaDistanciaProduceUnEncuentroEnElUltimoPasoDelRival.mismo_perfil
#print axioms CodexBAvocetasUnaDistanciaProduceUnEncuentroEnElUltimoPasoDelRival.coloca
#print axioms CodexBAvocetasUnaDistanciaProduceUnEncuentroEnElUltimoPasoDelRival.encuentro
