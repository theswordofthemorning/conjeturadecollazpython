import CodexBLaFronteraIzquierda

/- Codex B · R354. En una franja de anchura B no caben más de cuatro cambios con primer índice menor que B cuando la franja empieza en N≥5B. -/
namespace CodexBCuatroConIndicePequeno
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b u v h g d N B : ℕ}
set_option maxHeartbeats 2150000

variable {S : Finset ℕ}

def Cortas (x N B : ℕ) (S : Finset ℕ) :=
    ∀ j∈S, Cambio x j ∧ Cerca N B (primer x j) j

theorem a_lo_sumo_dos (f : Cortas x N B S)
    (u : ∀ t∈S, ∀ v∈S, primer x t=primer x v) : #S≤2 := by
  by_cases h : S.Nonempty
  · apply le_trans _ (Finset.card_le_two (a:=S.min' h) (b:=S.max' h))
    apply card_le_card
    intro t z
    simp only [mem_insert,mem_singleton]
    by_contra! e
    obtain ⟨a,b⟩ := f _ (S.min'_mem h)
    obtain ⟨c,d⟩ := f _ z
    obtain ⟨g,m⟩ := f _ (S.max'_mem h)
    have s := posicion a
    have r := posicion g
    rw [u _ (S.min'_mem h) _ z] at b s
    rw [u _ (S.max'_mem h) _ z] at m r
    exact dos_juntas s (posicion c) r b d m (lt_of_le_of_ne (min'_le _ _ z) e.1.symm)
      (lt_of_le_of_ne (le_max' _ _ z) e.2)
  simp [not_nonempty_iff_eq_empty.mp h]

def Buena (x B d j : ℕ) := Tramo (bits x) (primer x j) d B

theorem tres_buenas (f : Cortas x N B S) (p : 0<d) (q0 : d≤2*B)
    (g : ∀ j∈S, Buena x B d j) : #S≤3 := by
  by_cases h : S.Nonempty
  · let j := S.min' h
    have w : j∈S := S.min'_mem h
    have e : Cortas x N B (S.erase j) := fun _ a=>f _ (mem_erase.mp a).2
    have r (t : ℕ) (u : t∈S.erase j) (v : ℕ) (l : v∈S.erase j) :
        primer x t≤primer x v :=
      ultimo (posicion (f j w).1) (posicion (e t u).1) (f j w).2 (e t u).2
        (lt_of_le_of_ne (min'_le _ _ (mem_erase.mp u).2) (mem_erase.mp u).1.symm)
        (g j w) p q0 (g v (mem_erase.mp l).2)
    have t := a_lo_sumo_dos e (fun a b c k=>le_antisymm (r a b c k) (r c k a b))
    rw [card_erase_of_mem w] at t
    omega
  simp [not_nonempty_iff_eq_empty.mp h]

theorem cuatro (f : Cortas x N B S) : #S≤4 := by
  by_cases l : #S≤1
  · omega
  rw [card_le_one] at l
  push Not at l
  obtain ⟨a,b,c,e,t⟩ := l
  have ex : ∃ i∈S, ∃ j∈S, i<j := by
    rcases lt_or_gt_of_ne t with m|m
    · exact ⟨a,b,c,e,m⟩
    exact ⟨c,e,a,b,m⟩
  obtain ⟨i,z,j,u,v⟩ := ex
  obtain ⟨d,p,q0,g⟩ := comun (posicion (f _ z).1) (posicion (f _ u).1)
    (f _ z).2 (f _ u).2 v
  have y : Tramo (bits x) B d B := fun l a b=>
    g l (by have := (f _ z).2.2.2.2;have := (f _ u).2.2.2.2;omega) b
  have uno (a b : ℕ) (e : a∈S) (h : b∈S) (o : a<b) : Buena x B d a ∨ Buena x B d b :=
    solo_una (posicion (f _ e).1) (posicion (f _ h).1) (f _ e).2 (f _ h).2 o y q0
  have m : #(S.filter (fun j=>¬Buena x B d j))≤1 := by
    rw [card_le_one]
    intro a s b t
    obtain ⟨u,h⟩ := mem_filter.mp s
    obtain ⟨v,k⟩ := mem_filter.mp t
    rcases lt_trichotomy a b with r|r|r
    · exact False.elim (k ((uno a b u v r).resolve_left h))
    · exact r
    exact False.elim (h ((uno b a v u r).resolve_left k))
  have w : Cortas x N B (S.filter (Buena x B d)) := fun _ a=>f _ (mem_filter.mp a).1
  have r := tres_buenas w p q0 (fun _ a=>(mem_filter.mp a).2)
  have := card_filter_add_card_filter_not (s:=S) (Buena x B d)
  omega

end CodexBCuatroConIndicePequeno
#print axioms CodexBCuatroConIndicePequeno.a_lo_sumo_dos
#print axioms CodexBCuatroConIndicePequeno.tres_buenas
#print axioms CodexBCuatroConIndicePequeno.cuatro
