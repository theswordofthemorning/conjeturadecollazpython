import CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes

/- Codex B · R1934 · Avocetas. Se da una progresión completa que tiene el perfil mínimo hasta D y la rama inversa hasta L. Existe un solo representante en el bloque inicial de su módulo. -/
namespace CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasRecortarElIndice (suelo)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste estricto)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango positiva)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva (tarde)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta firme)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla paridad ultimo tramo valor cero siguiente)
open CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto (separar Supera)
open CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor (BajoTres esencial otra)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas sin_cita sin_busca)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior perfil Extremo)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (preparados retrocede)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja coincide)
open CodexBAvocetasDosPasosFijanElRestoDeLaGuia (recorte)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela iguala_pesos)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (distancia)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (separacion)
open CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar (primero)
open CodexBAvocetasLosPasosDelRivalDanElLargoExactoDeLaPruebaPorDistancia (extrae)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
variable {α β : ℚ}
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (inversas encadena domina paralelas)
open CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta (propia inversa_final prolonga iguala)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (cerrada)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (fijo)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElRelojMasLargoTambienDejaUnaDistanciaCuatroModuloSeis (tardio todos elimina)
open CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes (ambos fuerza rectangulo limpio)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (congruentes)

def Dos (D L n : ℕ) := Ras D n ∧ Extremo L n
def paso (D L : ℕ) := 2^D*3^inferior L

theorem junta_ambas (D L : ℕ) : ∃n<paso D L,Dos D L n := by
  obtain ⟨a,_,v⟩ := CodexBAvocetasUnaPalabraParaCadaListaDePesos.realiza (CodexBAvocetasLaGuiaLeidaHaciaAtras.posible L)
  obtain ⟨b,_,w⟩ := CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.existe D
  let u := junta L D a b
  have f (i : ℕ) (t : i≤L) : peso i u=perfil L i :=
    (CodexBAvocetasUnirDosPalabrasDeParidades.inicial t D a b).trans (v i t)
  have z : u/2^L<2^D := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,←pow_add]
    exact (arma L D a b).1
  have e := suelo L u
  rw [iguala_pesos f] at e
  refine ⟨iterar L u,?_,fun i t=>?_,u,rfl,f⟩
  · rw [paso,mul_comm]
    exact e.trans_le (Nat.mul_le_mul_left _ z)
  exact (CodexBAvocetasUnirDosPalabrasDeParidades.ultimo t L a b).trans (w i t)

theorem desplaza (h : Dos D L n) (q : ℕ) : Dos D L (n+paso D L*q) := by
  obtain ⟨a,u,rfl,v⟩ := h
  constructor
  · have e : iterar L u+paso D L*q≡iterar L u [MOD 2^D] := by simp [Nat.ModEq,paso,mul_assoc]
    exact fun i l=>(decide_pesos.mp e i l).trans (a i l)
  refine ⟨u+2^L*(2^D*q),?_,?_⟩
  · rw [(alzar ..).1,iguala_pesos v,paso];ring
  have r : u+2^L*(2^D*q)≡u [MOD 2^L] := by simp [Nat.ModEq]
  exact fun i l=>(decide_pesos.mp r i l).trans (v i l)

theorem divide (h : Dos D L n) (v : Dos D L x) (t : n≤x) : paso D L∣x-n :=
  ((show Nat.Coprime 2 3 by decide).pow D (inferior L)).mul_dvd_of_dvd_of_dvd
    ((Nat.modEq_iff_dvd' t).mp (mismo_resto fun i l=>(h.1 i l).trans (v.1 i l).symm))
    ((Nat.modEq_iff_dvd' t).mp (congruentes h.2 v.2))

theorem clase (D L : ℕ) : ∃r<paso D L,∀n,Dos D L n ↔ ∃q,n=r+paso D L*q := by
  obtain ⟨r,a,w⟩ := junta_ambas D L
  refine ⟨r,a,fun n=>⟨fun h=>?_,?_⟩⟩
  · have l : r≤n := by
      by_contra! t
      have := Nat.le_of_dvd (by omega : 0<r-n) (divide h w t.le)
      omega
    obtain ⟨q,v⟩ := divide w h l
    exact ⟨q,by omega⟩
  rintro ⟨q,rfl⟩
  exact desplaza w q

end CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna
#print axioms CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna.junta_ambas
#print axioms CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna.desplaza
#print axioms CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna.divide
#print axioms CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna.clase
