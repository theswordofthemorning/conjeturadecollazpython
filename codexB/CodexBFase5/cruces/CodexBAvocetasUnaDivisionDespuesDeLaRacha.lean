import CodexBAvocetasLasPrimerasImagenesMaximas

/- Codex B · R1466 · Avocetas. Tras dos o más impares iniciales, todavía se gana al paso siguiente, sea par o impar. -/
namespace CodexBAvocetasUnaDivisionDespuesDeLaRacha
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza misma_clase positiva_x)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo)
open IgualdadIdentitaria (Collatz)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo)
open CodexBAvocetasElMinimoEnteroDeLasLlegadas (minimo visita_min acota)
open CodexBAvocetasElSiguienteDeUnaClase (siguiente)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasUnIntervaloDeTresMediosSinGanadores (fin Franja Copia cubre agota)
open CodexBAvocetasQuienEstrenaUnVertice (Nuevo prefijo unico inicio)
open CodexBAvocetasElMapaAntesDelCorte (mapa esta dentro crece)
open CodexBAvocetasLosEstrenosCuentanElCrecimiento (activos miembro reduce cantidad)
open CodexBAvocetasCerrarSinPedirSocioMenor (Completo sin_activos completo criterio franja)
open CodexBAvocetasLasDosPruebasConCualquierCierre (copia)
open CodexBAvocetasElUltimoFondoEnElIntervalo (Siempre caracter)
open CodexBAvocetasLaListaFinalDeLosEstrenos (finales finalista queda fija)
open CodexBAvocetasLaPendienteEnteraDeCadaMapa (pendiente inferior afin cero sin_fuga)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElPrimerOrigenAlCorte (Llega menor llega cota propio gana desciende limite)
open CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos (tope cabe baja sucesor tramo acorta)
open CodexBAvocetasBastaElPrimerPasoQueSale (Sale todos pocos)
open CodexBAvocetasLosGanadoresDeLaSalida (mejor retrocede alta origen sigue)
open CodexBAvocetasLosDosPredecesoresDeUnaVisita (retro inversa alcanza)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida pleno)

theorem por_unico (h : Vence d n) (g : n≤y)
    (u : iterar (d+1) n=y) (v : ∀x,T x=y → x=iterar d n) : Vence (d+1) n := by
  intro k l x e
  rw [u] at e
  cases k with
  | zero => rw [iterar] at e;omega
  | succ k =>
    rw [ultimo] at e
    exact h k (by omega) x (v _ e)

theorem tres (a : 0<d) (e : n+1=2^d*b) : (iterar d n+1)%3=0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  rw [salida e,pow_succ',mul_assoc]
  omega

theorem extra (l : 2≤d) (e : n+1=2^d*b) : Vence (d+1) n := by
  have casos : ∃q,b=2*q ∨ b=2*q+1 := ⟨b/2,by omega⟩
  rcases casos with ⟨q,r|r⟩
  · apply pleno (b:=q)
    rw [e,r,pow_succ,mul_assoc]
  have a := salida e
  have o : 3^d%2=1 := by
    clear a e l
    induction d with
    | zero => decide
    | succ d ih => rw [pow_succ];omega
  rw [r,mul_add,←mul_assoc,mul_one,mul_comm (3^d) 2,mul_assoc] at a
  have t := tres (by omega : 0<d) e
  have p : 2*2^d≤3^d := by
    clear a e o t
    induction d,l using Nat.le_induction with
    | base => decide
    | succ d _ ih => rw [pow_succ,pow_succ,←mul_assoc];omega
  have u := Nat.mul_le_mul_right b p
  rw [mul_assoc,←e,←salida e] at u
  have j : iterar (d+1) n=iterar d n/2 := by
    rw [ultimo,T]
    split <;> omega
  apply por_unico (pleno e) (by omega) j
  intro x f
  rw [inversa] at f
  omega

end CodexBAvocetasUnaDivisionDespuesDeLaRacha
#print axioms CodexBAvocetasUnaDivisionDespuesDeLaRacha.por_unico
#print axioms CodexBAvocetasUnaDivisionDespuesDeLaRacha.tres
#print axioms CodexBAvocetasUnaDivisionDespuesDeLaRacha.extra
