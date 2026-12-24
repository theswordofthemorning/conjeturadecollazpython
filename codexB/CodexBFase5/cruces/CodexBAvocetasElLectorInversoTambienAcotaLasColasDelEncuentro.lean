import CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes

/- Codex B · R2020 · Avocetas. El paso inverso sólo necesita el tope de exceso en la fecha que reconstruye. La verificación desde el estado final vale incluso si se sobrepasó el tope en fechas más tempranas. -/
namespace CodexBAvocetasElLectorInversoTambienAcotaLasColasDelEncuentro
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia cubierto)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (Rota distintas)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa rango avanza)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia descompone pesos)
open CodexBAvocetasLaTransicionEnteraDeLasDosVisitas (siguiente)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (cerrado)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (diferencia)
open CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio (saldo)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (factoriza identidad)
open CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro (Techo antes)
open CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion (Estado Responde raiz previo fin regresa)
open CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal (pasa)
open CodexBAvocetasUnLectorDeSufijosQueExcluyeDistanciasSinTope (revisa conserva)
open CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho (Unica faltan)
open CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso (seis_cota hasta_seis)
open CodexBAvocetasLaDistanciaSeEncuentraEnLaTrayectoriaDelPropioRival (Sufijo)
open CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear (Alinea temprana ambos)
open CodexBAvocetasDosAlturasEnLaTrayectoriaDelMismoRival (corte)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (ultimo)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (Ras)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (positiva)

theorem un_paso {v : Estado} (w : Franja α L n) (h : Paralela L n (n+j))
    (b : Rota L n (n+j)) (l : i<L) (e : Responde v α (i+1) n j)
    (u : peso i (n+j)≤peso i n+H) :
    pasa (3^H) v (iterar i n%2) (iterar i (n+j)%2)=true := by
  let r := previo v (iterar i n%2) (iterar i (n+j)%2)
  have g : Responde r α i n j := regresa w h l e
  have p : r.l<r.u := by exact_mod_cast lt_of_le_of_lt g.2.1.1 g.2.1.2
  have a : potencia i n (n+j)≤3^H := Nat.pow_le_pow_right (by decide)
    (show peso i (n+j)-peso i n≤H by omega)
  unfold pasa
  dsimp only
  apply decide_eq_true
  refine ⟨p,?_⟩
  rw [←show r=previo v (iterar i n%2) (iterar i (n+j)%2) from rfl,
    g.2.2.1,g.2.2.2,e.2.2.1,e.2.2.2]
  exact ⟨by unfold potencia;positivity,a,antes h b l,pesos h l,siguiente h l⟩

theorem baja {v : Estado} (w : Franja α L n) (h : Paralela L n (n+j))
    (b : Rota L n (n+j)) (l : i≤L) (e : Responde v α i n j)
    (p : revisa (3^H) k v=true) (a : r≤ i)
    (u : ∀s,r≤s → s< i → peso s (n+j)≤peso s n+H) : i<r+k := by
  induction k generalizing i v with
  | zero => simp [revisa] at p
  | succ k ih =>
    rcases a.eq_or_lt with rfl|t
    · omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    have z := conserva p (Nat.mod_two_eq_zero_or_one (iterar i n))
      (Nat.mod_two_eq_zero_or_one (iterar i (n+j)))
      (un_paso w h b l e (u i (by omega) (by omega)))
    have g := ih (by omega : i≤L) (regresa w h l e) z (by omega)
      (fun s q f=>u s q (by omega))
    omega

end CodexBAvocetasElLectorInversoTambienAcotaLasColasDelEncuentro
#print axioms CodexBAvocetasElLectorInversoTambienAcotaLasColasDelEncuentro.un_paso
#print axioms CodexBAvocetasElLectorInversoTambienAcotaLasColasDelEncuentro.baja
