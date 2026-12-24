import CodexBAvocetasLaPuntuacionDeCadaLlegada

/- Codex B · R1384 · Avocetas. Existe un máximo de las puntuaciones con desempate por el origen menor. -/
namespace CodexBAvocetasElMejorDeUnDestinoHastaHoy
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina producto)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida Menor test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz corta_menor)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence no_baja copia_menor)
open CodexBAvocetasElPrimerIndiceElegido (primero marca menos creciente positivo)
open CodexBAvocetasCuantoTiempoEsperaElPrimerIndice (umbral)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa previa tercios origen)
open CodexBAvocetasLosRivalesQuePuedenGanar (cerca radio)
open CodexBAvocetasUnConcursoEnUnIntervaloFinito (Caja reduce inicio desempata)
open CodexBAvocetasUnaFranjaDeUnTercioDelPeso (exacta lectura comun)
open CodexBAvocetasLaVentajaDeUnPesoMenor (estricto)
open CodexBAvocetasLaPuntuacionDeCadaLlegada (puntos ahora escala misma_fecha)

def Llega (B d y k x : ℕ) := k≤d ∧ x≤B ∧ iterar k x=y

def Mejor (B d y k x : ℕ) := Llega B d y k x ∧
    ∀j z, Llega B d y j z → puntos d j z≤puntos d k x ∧
                            (puntos d j z=puntos d k x → x≤z)

theorem elige (a : Llega B d y k x) : ∃j z, Mejor B d y j z := by
  classical
  let s := ((range (d+1)) ×ˢ (range (B+1))).filter (fun t=>iterar t.1 t.2=y)
  have m (u v : ℕ) : (u,v)∈s ↔ Llega B d y u v := by
    simp only [s,mem_filter,mem_product,mem_range,Nat.lt_succ_iff,Llega,and_assoc]
  obtain ⟨⟨j,z⟩,g,b⟩ := s.exists_max_image (fun t=>puntos d t.1 t.2)
    ⟨(k,x),(m ..).mpr a⟩
  have h : ∃v, ∃u, Llega B d y u v ∧ puntos d u v=puntos d j z :=
    ⟨z,j,(m ..).mp g,rfl⟩
  obtain ⟨u,t,r⟩ := Nat.find_spec h
  refine ⟨u,Nat.find h,t,fun i n e=>?_⟩
  rw [r]
  exact ⟨b (i,n) ((m ..).mpr e),fun l=>Nat.find_min' h ⟨i,e,l⟩⟩

theorem conserva (h : Mejor B d y k x) : Caja B k x := by
  constructor
  · intro j l z t g
    rw [h.1.2.2] at g
    exact (escala l h.1.1).mp (h.2 j z ⟨l.trans h.1.1,t,g⟩).1
  intro z t a g
  rw [h.1.2.2] at g
  exact (h.2 k z ⟨h.1.1,t,g⟩).2 (by rw [puntos,puntos,a])

end CodexBAvocetasElMejorDeUnDestinoHastaHoy
#print axioms CodexBAvocetasElMejorDeUnDestinoHastaHoy.elige
#print axioms CodexBAvocetasElMejorDeUnDestinoHastaHoy.conserva
