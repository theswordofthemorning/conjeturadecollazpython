import CodexBAvocetasUnaDivisionDespuesDeLaRacha

/- Codex B · R1467 · Avocetas. En toda fecha d de cuatro en adelante, cualquier L desde dos elevado a d menos uno tiene un origen activo explícito. -/
namespace CodexBAvocetasLaColumnaQueImpideCerrar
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
open CodexBAvocetasLasPrimerasImagenesMaximas (maximo antes salida pleno)
open CodexBAvocetasUnaDivisionDespuesDeLaRacha (extra)

theorem obstruye (l : 4≤d) (e : n+1=2^(d-1)*b) (p : 0<n) (u : n≤L)
    (h : 2*(L+1)<3*(n+1)) : Nuevo L d n := by
  obtain ⟨a,z⟩ : ∃a,d=a+2 := ⟨d-2,by omega⟩
  subst d
  rw [show a+2-1=a+1 by omega,pow_succ',mul_assoc] at e
  have q : n%2=1 := by omega
  have t : T n+1=2^a*(3*b) := by
    rw [mul_left_comm,T]
    split <;> omega
  exact alta p q u (by rw [T];split <;> omega) (extra (by omega) t)

theorem bloque (a : 0<A) (l : 2*A≤L+1) :
    ∃n b,n+1=A*b ∧ 0<n ∧ n≤L ∧ 2*(L+1)<3*(n+1) := by
  let b := (L+1)/A
  have p : 2≤b := (Nat.le_div_iff_mul_le a).mpr l
  have t : A*b≤L+1 := Nat.mul_div_le ..
  have v : 2*A≤A*b := by rw [mul_comm 2];exact Nat.mul_le_mul_left _ p
  have w : L+1<A*(b+1) := by
    rw [mul_add,mul_one]
    have g := Nat.mod_add_div (L+1) A
    have r := Nat.mod_lt (L+1) a
    dsimp [b]
    omega
  rw [mul_add,mul_one] at w
  exact ⟨A*b-1,b,by omega,by omega,by omega,by omega⟩

theorem activo (l : 4≤d) (q : 2^d≤L+1) : ∃n,Nuevo L d n := by
  have a : 2*2^(d-1)≤L+1 := by rw [←pow_succ',Nat.sub_add_cancel (by omega)];exact q
  obtain ⟨n,b,e,p,u,h⟩ := bloque (by positivity) a
  exact ⟨_,obstruye l e p u h⟩

theorem cota (l : 4≤d) (t : Completo L d) : L+1<2^d := by
  by_contra! q
  obtain ⟨n,a⟩ := activo l q
  exact eq_empty_iff_forall_notMem.mp (sin_activos t) n (miembro.mpr a)

end CodexBAvocetasLaColumnaQueImpideCerrar
#print axioms CodexBAvocetasLaColumnaQueImpideCerrar.obstruye
#print axioms CodexBAvocetasLaColumnaQueImpideCerrar.bloque
#print axioms CodexBAvocetasLaColumnaQueImpideCerrar.activo
#print axioms CodexBAvocetasLaColumnaQueImpideCerrar.cota
