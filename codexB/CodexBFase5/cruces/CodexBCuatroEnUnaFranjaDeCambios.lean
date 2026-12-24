import CodexBElCuartoObligaAGirar

/- Codex B · R357. En N≤j<N+B con 5B≤N sólo caben cuatro primeras parejas, sin hipótesis de altura ni de terminación. -/
namespace CodexBCuatroEnUnaFranjaDeCambios
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaDistanciaEntreCambios (intervalo)
open CodexBElSiguienteSegundoIndice (orden otra salto basico crece)
open CodexBTresBloquesDobles (Doble gira)
open CodexBGirarAdelantaLaPareja (desde doble no_gira)
open CodexBFibonacciEnLasPrimerasParejas (Banda Escala tres dos)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia exactamente comienzo)
open Finset Classical
open CodexBCuantasParejasTomaUnaSemilla (posicion cuadrado lista cambios)
open CodexBLongitudDeUnaCopia (por_fecha copia)
open CodexBDosBloquesDeParidad (criterio)
open CodexBLaUltimaAlarmaAparente (tope fin ultima limpio)
open CodexBCuantasParejasTomaUnaSemilla (primer)
open CodexBElInicioDeCadaCambio (unica)
open CodexBElPeriodoBreveDelCentro (Cerca Tramo copia_a diferentes paso comun empuja)
open CodexBLaFronteraIzquierda (anterior solo_una ultimo dos_juntas)
open CodexBCuatroConIndicePequeno (Cortas Buena cuatro a_lo_sumo_dos)
open CodexBElPeriodoLlegaAlSegundo (pasa quedan)
open CodexBElCuartoObligaAGirar (descarta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b u v h g d N B : ℕ}
set_option maxHeartbeats 2150000

variable {S : Finset ℕ}

theorem cardinal_dos (h : ∀ a∈S, ∀ b∈S, ∀ c∈S, a<b → b<c → False) :
    #S≤2 := by
  by_cases g : S.Nonempty
  · apply le_trans _ (Finset.card_le_two (a:=S.min' g) (b:=S.max' g))
    apply card_le_card
    intro t z
    simp only [mem_insert,mem_singleton]
    by_contra! e
    exact h _ (S.min'_mem g) t z _ (S.max'_mem g)
      (lt_of_le_of_ne (min'_le _ _ z) e.1.symm) (lt_of_le_of_ne (le_max' _ _ z) e.2)
  simp [not_nonempty_iff_eq_empty.mp g]

theorem tres_cortas (f : Cortas x N B S) : #S≤3 := by
  by_cases g : S.Nonempty
  · let j := S.min' g
    have e : j∈S := S.min'_mem g
    have a : #(S.erase j)≤2 := by
      apply cardinal_dos
      intro t h v k n l p q
      obtain ⟨b,c⟩ := f _ e
      obtain ⟨d,r⟩ := f _ (mem_erase.mp h).2
      obtain ⟨u,w⟩ := f _ (mem_erase.mp k).2
      obtain ⟨y,z⟩ := f _ (mem_erase.mp l).2
      exact descarta (posicion b) (posicion d) (posicion u) (posicion y) c r w z
        (lt_of_le_of_ne (min'_le _ _ (mem_erase.mp h).2) (mem_erase.mp h).1.symm) p q
    rw [card_erase_of_mem e] at a
    omega
  simp [not_nonempty_iff_eq_empty.mp g]

theorem franja (l : 5*B≤N)
    (e : ∀ j∈S, Cambio x j ∧ N≤j ∧ j<N+B) : #S≤4 := by
  let F := fun j=>primer x j<B
  have uno (j : ℕ) (a : j∈S) (t : ℕ) (b : t∈S) (h : j<t) : F j ∨ F t := by
    obtain ⟨f,r,s⟩ := e _ a
    obtain ⟨g,u,w⟩ := e _ b
    have := basico (posicion f) (posicion g) h
    unfold F
    omega
  have m : #(S.filter (fun j=>¬F j))≤1 := by
    rw [card_le_one]
    intro a s b t
    obtain ⟨u,h⟩ := mem_filter.mp s
    obtain ⟨v,k⟩ := mem_filter.mp t
    rcases lt_trichotomy a b with r|r|r
    · exact False.elim (k ((uno a u b v r).resolve_left h))
    · exact r
    exact False.elim (h ((uno b v a u r).resolve_left k))
  have z : Cortas x N B (S.filter F) := by
    intro j a
    obtain ⟨f,r,s⟩ := e _ (mem_filter.mp a).1
    exact ⟨f,l,r,s,(mem_filter.mp a).2⟩
  have w := tres_cortas z
  have := card_filter_add_card_filter_not (s:=S) F
  omega

end CodexBCuatroEnUnaFranjaDeCambios
#print axioms CodexBCuatroEnUnaFranjaDeCambios.cardinal_dos
#print axioms CodexBCuatroEnUnaFranjaDeCambios.tres_cortas
#print axioms CodexBCuatroEnUnaFranjaDeCambios.franja
