import CodexBLaUltimaAlarmaAparente

/- Codex B · R347. Una lista finita recoge todos los cambios de la semilla, aun si nunca se repite. Queda por saber si hay una última entrada real. -/
namespace CodexBUnaListaDeTodosLosCambios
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k m n p q r t a b u v h g : ℕ}
set_option maxHeartbeats 2150000

def finReal (x j : ℕ) := Cambio x j ∧ iterar (primer x j) x = iterar j x

noncomputable def aparentes (x h : ℕ) :=
  (cambios x (tope h)).filter (fun j=>iterar (primer x j) x≠iterar j x)

theorem aparente (l : x<2^h) : j∈aparentes x h ↔
    Cambio x j ∧ iterar (primer x j) x≠iterar j x := by
  simp only [aparentes,cambios,mem_filter,mem_range]
  refine ⟨fun a=>⟨a.1.2,a.2⟩,fun ⟨a,b⟩=>⟨⟨?_,a⟩,b⟩⟩
  have := fin l (posicion a) b
  omega

theorem final (g : finReal x j) (e : Cambio x t) : t≤j :=
  le_of_not_gt (fun l=>(otra (posicion g.1) (posicion e) l).1 g.2)

theorem cota (x h : ℕ) : #(aparentes x h)≤2*(Nat.log 2 (tope h)+1)^2 :=
  le_trans (card_filter_le ..) (lista x _)

theorem todas (l : x<2^h) : ∃ S : Finset ℕ,
    #S≤2*(Nat.log 2 (tope h)+1)^2+1 ∧ (∀ j, j∈S ↔ Cambio x j) ∧
    (∀ i j k, Primera x k i j → j∈S ∧ i=primer x j) := by
  suffices ∃ S : Finset ℕ, #S≤2*(Nat.log 2 (tope h)+1)^2+1 ∧
      ∀ j, j∈S ↔ Cambio x j by
    obtain ⟨S,t,u⟩ := this
    exact ⟨S,t,u,fun _ j _ p=>⟨(u j).mpr (cambia p),
      CodexBElInicioDeCadaCambio.unica p (posicion (cambia p))⟩⟩
  by_cases f : ∃ j, finReal x j
  · obtain ⟨j,g⟩ := f
    refine ⟨insert j (aparentes x h),(card_insert_le ..).trans (Nat.succ_le_succ (cota _ _)),?_⟩
    intro t
    rw [mem_insert,aparente l]
    refine ⟨fun a=>a.elim (fun e=>e.symm ▸ g.1) And.left,fun e=>?_⟩
    by_cases r : iterar (primer x t) x = iterar t x
    · exact .inl (le_antisymm (final g e) (final ⟨e,r⟩ g.1))
    exact .inr ⟨e,r⟩
  refine ⟨aparentes x h,(cota _ _).trans (Nat.le_succ _),?_⟩
  intro j
  rw [aparente l]
  exact ⟨And.left,fun a=>⟨a,fun t=>f ⟨j,a,t⟩⟩⟩

theorem cierre (h : finReal x j) :
    (∀ i<j, Distintos x i) ∧ ¬Distintos x j := by
  have g := posicion h.1
  exact ⟨fun i l u v a b d=>g.2.2.2 u v a (by omega) (by rw [d]),
    fun t=>t _ _ g.1 le_rfl h.2⟩

theorem real (a : ∀ i<j, Distintos x i) (d : ¬Distintos x j) : finReal x j := by
  unfold Distintos at d
  push Not at d
  obtain ⟨r,t,l,b,e⟩ := d
  have z : t=j := le_antisymm b (le_of_not_gt (fun c=>a _ c _ _ l le_rfl e))
  subst t
  let k := max j ((x+1)*306+1)
  obtain ⟨i,u,g⟩ := existe (show ¬Separa x k from
    fun v=>v _ _ l (le_max_left ..) (by rw [e]))
  have m : iterar i x = iterar u x :=
    ultima (h:=x+1) (by have := Nat.lt_two_pow_self (n:=x+1);omega) g
      (by unfold tope k;omega)
  have w : u=j := le_antisymm (le_of_not_gt (fun c=>g.2.2.2 _ _ l c (by rw [e])))
    (le_of_not_gt (fun c=>a _ c _ _ g.1 le_rfl m))
  subst u
  refine ⟨cambia g,?_⟩
  rwa [←CodexBElInicioDeCadaCambio.unica g (posicion (cambia g))]

end CodexBUnaListaDeTodosLosCambios
#print axioms CodexBUnaListaDeTodosLosCambios.aparente
#print axioms CodexBUnaListaDeTodosLosCambios.final
#print axioms CodexBUnaListaDeTodosLosCambios.cota
#print axioms CodexBUnaListaDeTodosLosCambios.todas
#print axioms CodexBUnaListaDeTodosLosCambios.cierre
#print axioms CodexBUnaListaDeTodosLosCambios.real
