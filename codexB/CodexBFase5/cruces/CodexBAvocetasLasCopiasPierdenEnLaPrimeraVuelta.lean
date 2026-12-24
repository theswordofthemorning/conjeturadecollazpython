import CodexBAvocetasLaFechaExplicitaDelSegundoTest

/- Codex B · R1435 · Avocetas. La vuelta misma construye un socio menor para cada copia alta y para todos los plazos posteriores. -/
namespace CodexBAvocetasLasCopiasPierdenEnLaPrimeraVuelta
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza misma_clase positiva_x)
open CodexBAvocetasUnaRepeticionDescartaLaRama (vuelta)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo visita)
open IgualdadIdentitaria (Identicos identicos_refl identicos_symm identicos_trans LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo)
open CodexBAvocetasElMinimoEnteroDeLasLlegadas (fuerza)
open CodexBAvocetasLaExcepcionQueNoSeVa (Excepcion persiste ciclica)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasCuandoElRecordBastaParaElIntervalo (necesaria)
open CodexBAvocetasUnIntervaloDeTresMediosSinGanadores (fin Franja Copia cubre agota)
open CodexBAvocetasElRecintoDeUnaFranja (recinto cantidad bajo visita_corta)
open CodexBAvocetasLaUltimaFechaNoAnadeVertices (todas_dentro)
open CodexBAvocetasElPlazoDelRecintoFinito (pareja_fecha recorta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

def Repite (N n : ℕ) := ∃i j, i<j ∧ j≤N ∧ iterar i n=iterar j n

theorem vencida (p : 0<n) (l : i<j) (e : iterar i n=iterar j n) (u : 0<b) :
    ¬Vence j (n+2^j*b) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l.le
  have t := e.symm
  rw [sumar] at t
  have a := vuelta (BasesPadres.positivo i n p) t (by omega)
  let x := n+2^i*(3^peso r (iterar i n)*b)
  have h : x<n+2^(i+r)*b := by
    dsimp [x]
    rw [pow_add,mul_assoc (2^i) (2^r)]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right a u) (by positivity)) n
  have f : iterar i x=iterar (i+r) (n+2^(i+r)*b) := by
    dsimp [x]
    rw [(alzar ..).1,(alzar (i+r) ..).1,suma,pow_add,mul_assoc,←e]
  exact fun v=>h.not_ge (v i l.le x f)

theorem altas (p : 0<n) (a : Repite N n) (u : 0<b) :
    ¬Vence N (n+2^N*b) := by
  obtain ⟨i,j,l,v,e⟩ := a
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le v
  intro h
  have g := precede h v
  rw [pow_add,mul_assoc] at g
  exact vencida p l e (by positivity : 0<2^r*b) g

end CodexBAvocetasLasCopiasPierdenEnLaPrimeraVuelta
#print axioms CodexBAvocetasLasCopiasPierdenEnLaPrimeraVuelta.vencida
#print axioms CodexBAvocetasLasCopiasPierdenEnLaPrimeraVuelta.altas
