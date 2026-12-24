import CodexBElInicioDeCadaCambio

/- Codex B · R345. Hasta ancho N sólo puede haber dos cambios por celda de la cuadrícula de escalas del primer índice y el periodo. -/
namespace CodexBCuantasParejasTomaUnaSemilla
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k m n p q r t a b u v h g : ℕ}
set_option maxHeartbeats 2150000

noncomputable def primer (x j : ℕ) :=
  if h : Cambio x j then choose (aparece h) else 0

noncomputable def celda (x j : ℕ) :=
  (Nat.log 2 (primer x j+1),Nat.log 2 (j-primer x j))

noncomputable def cambios (x n : ℕ) := (range (n+1)).filter (Cambio x)

theorem posicion (h : Cambio x j) : Primera x j (primer x j) j := by
  rw [primer,dite_eq_left h]
  exact choose_spec (aparece h)

theorem escala (h : 0 < i) : Escala i (Nat.log 2 i) :=
  ⟨Nat.pow_log_le_self _ h.ne',Nat.lt_pow_succ_log_self (by decide) _⟩

theorem datos (h : Cambio x j) (e : celda x j=(a,b)) :
    Primera x j (primer x j) j ∧ Escala (primer x j+1) a ∧ Escala (j-primer x j) b := by
  have k := posicion h
  have u := k.1
  simp only [celda,Prod.mk.injEq] at e
  rw [←e.1,←e.2]
  exact ⟨k,escala (by omega),escala (by omega)⟩

theorem a_lo_sumo_dos {S : Finset ℕ} (g : ∀ j∈S, Cambio x j ∧ celda x j=(a,b)) :
    #S≤2 := by
  by_cases h : S.Nonempty
  · apply le_trans _ (Finset.card_le_two (a:=S.min' h) (b:=S.max' h))
    apply card_le_card
    intro j u
    simp only [mem_insert,mem_singleton]
    by_contra! z
    obtain ⟨m,v,w⟩ := datos (g _ (min'_mem S h)).1 (g _ (min'_mem S h)).2
    obtain ⟨d,i,f⟩ := datos (g _ u).1 (g _ u).2
    obtain ⟨k,r,t⟩ := datos (g _ (max'_mem S h)).1 (g _ (max'_mem S h)).2
    exact dos m d k (lt_of_le_of_ne (min'_le _ _ u) z.1.symm)
      (lt_of_le_of_ne (le_max' _ _ u) z.2) v i r w f t
  simp [not_nonempty_iff_eq_empty.mp h]

theorem cuadrado {S : Finset ℕ} (g : ∀ j∈S, Cambio x j ∧ j≤n) :
    #S≤2*(Nat.log 2 n+1)^2 := by
  let W := range (Nat.log 2 n+1)
  have e : (Nat.log 2 n+1)^2= #(W ×ˢ W) := by simp [W,pow_two]
  rw [e]
  apply card_le_mul_card_image_of_maps_to (f:=celda x)
  · intro j m
    obtain ⟨h,k⟩ := g j m
    have := (posicion h).1
    simp only [celda,W,mem_product,mem_range]
    exact
      ⟨Nat.lt_succ_of_le (Nat.log_mono_right (by omega)),
        Nat.lt_succ_of_le (Nat.log_mono_right (by omega))⟩
  rintro ⟨a,b⟩ _
  exact a_lo_sumo_dos (fun _ v=>⟨(g _ (mem_filter.mp v).1).1,(mem_filter.mp v).2⟩)

theorem lista (x n : ℕ) : #(cambios x n)≤2*(Nat.log 2 n+1)^2 :=
  cuadrado (fun _ v=>⟨(mem_filter.mp v).2,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp v).1)⟩)

end CodexBCuantasParejasTomaUnaSemilla
#print axioms CodexBCuantasParejasTomaUnaSemilla.posicion
#print axioms CodexBCuantasParejasTomaUnaSemilla.escala
#print axioms CodexBCuantasParejasTomaUnaSemilla.datos
#print axioms CodexBCuantasParejasTomaUnaSemilla.a_lo_sumo_dos
#print axioms CodexBCuantasParejasTomaUnaSemilla.cuadrado
#print axioms CodexBCuantasParejasTomaUnaSemilla.lista
