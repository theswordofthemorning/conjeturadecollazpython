import CodexBAvocetasCadaBloqueDeColumnasSeRepiteConSusAciertosYSusFallos

/- Codex B · R1977 · Avocetas. El lector recorre todos los desplazamientos positivos hasta un tope. El único salto deliberado es el de la columna seis. -/
namespace CodexBAvocetasDescartarTodosLosVecinosMenosElDeDistanciaSeis
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (cuando unica)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma extiende)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (excluye ninguna)
open CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases (Centro fila lado)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos (despues traslada)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (muchas)
open CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos (corto)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta (recurrente)
open CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta (ancla)
open CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble (origen centro)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (Ras)
open CodexBAvocetasUnTopeComunParaTodasLasPrimerasReunionesOrdenadas (Limite reduce_franja por_tamano finito)
open CodexBAvocetasUnMismoPrefijoConservaTambienTodosLosFracasos (Perfil minimos misma_firma a_igual_resto copia)
open CodexBAvocetasTodoElCatalogoCabeEnUnaTrayectoriaDeDosVecesElTope (modelo catalogo tabla encuentro)
open CodexBAvocetasUnaSolaEsperaParaTodasLasFilasDelCatalogo (Ventana existe_ventana amplia comun)
open CodexBAvocetasLaCopiaRetornaEnTodaTablaYEnTodaGuiaSuficientementeLargas (Inversa Directa inversa_de_copia directa_de_copia)
open CodexBAvocetasCadaBloqueDeColumnasSeRepiteConSusAciertosYSusFallos (Repite ventanas todas)
open CodexBAvocetasUnSoloCertificadoParaCadaListaDeDistancias (prueba)
open CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres (Banda perfil)
open CodexBAvocetasSoloUnaBandaParaLaReunionASeis (si_y_solo_si necesita)

theorem descarta (p : prueba b j=true) (h : Franja α L n) : ¬Paralela L n (n+j) := by
  intro a
  have z : Entre 2 2 3 (relativa α 0 n) := by
    unfold Entre relativa inversa
    rw [peso]
    norm_num
    constructor <;> linarith only [h.1,h.2.1]
  have r := ninguna h a (Nat.zero_le L) (by decide : 0<2) z b
  have v : prueba b j=false := by
    simpa [prueba,CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso.potencia,CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas.distancia,peso,iterar] using r
  rw [p] at v
  contradiction

def lista (b : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (decide (k+1=6) || prueba b (k+1)) && lista b k

theorem comprueba (p : lista b J=true) (h : Franja α L n)
    (t : 0<j) (u : j≤J) (v : Paralela L n (n+j)) : j=6 := by
  induction J with
  | zero => omega
  | succ J ih =>
    rw [lista,Bool.and_eq_true] at p
    rcases u.eq_or_lt with rfl|u
    · by_cases e : J+1=6
      · exact e
      have g : prueba b (J+1)=true := by simpa [e] using p.1
      exact (descarta g h v).elim
    exact ih p.2 (by omega)

end CodexBAvocetasDescartarTodosLosVecinosMenosElDeDistanciaSeis
#print axioms CodexBAvocetasDescartarTodosLosVecinosMenosElDeDistanciaSeis.descarta
#print axioms CodexBAvocetasDescartarTodosLosVecinosMenosElDeDistanciaSeis.comprueba
