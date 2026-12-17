/- Conexión de un lado a un destino por un prefijo gratuito y una cola acotada.
   Sin axiomas de densidad ni hipótesis de terminación. -/
import RedSinPlazo
import PisoMinimo
namespace TransferenciaMasa
open Salidas RaicesGrafo TerminalesHuella FechasTerminales RedHuellas
open InduccionImpares IndiceTerminal

variable {L H k l x y n m v : Nat}

def Cubierto (L H x n : Nat) :=
  ∀ i, H ≤ i → i < n → Nueva (iterar i x) → 16*iterar (i+1) x < 9*L+2

theorem sufijo (p : ∀ j, H < j → j ≤ n → 16*iterar j x < 9*L+2) :
    Cubierto L H x n :=
  fun i a b _ => p (i+1) (by omega) b

theorem encuentro (u : k<L) (p : Lado k x) (w : l<L) (q : Lado l y)
    (a : Cubierto L H x n) (b : Cubierto L H y m)
    (e : iterar n x = iterar m y) : Red L H x y := by
  have d := RedSinPlazo.altura n p u a
  have f := RedSinPlazo.altura m q w b
  rw [e] at d
  obtain ⟨s,t⟩ := hay (positivo (positivoLado q) m)
  exact .unir (d s t) (.vuelta (f s t))

theorem parInicial (d : 32 ∣ x) (i : Nat) (h : i < 5) : iterar i x % 2 = 0 := by
  obtain ⟨a,rfl⟩ := d
  have paso' (b : Nat) : T (2*b) = b := Salidas.paso _ (.inl rfl)
  rw [show 32*a = 2*(2*(2*(2*(2*a)))) by omega]
  have r : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases r with rfl|rfl|rfl|rfl|rfl <;> simp [iterar,paso']

theorem cinco (g : 0<x) (d : 32 ∣ x)
    (b : ∀ j, 5 < j → j ≤ n → 16*iterar j x < 9*L+2) : Cubierto L H x n := by
  intro i _ h nov
  by_cases e : i < 5
  · have := parInicial d i e
    have := FechasTerminales.ocho (positivo g i) nov
    omega
  exact b (i+1) (by omega) h

theorem anterior (v : Nat) (e : Elegido v) (t : 146 ≤ v) :
    ∃ w, w<v ∧ Elegido w ∧ origen w + 648 = origen v := by
  unfold Elegido Clases at e
  dsimp at e
  by_cases p : v%2=0
  · refine ⟨v-144, by omega, ?_, ?_⟩
    · unfold Elegido Clases
      dsimp
      omega
    unfold origen
    split <;> omega
  refine ⟨v-16, by omega, ?_, ?_⟩
  · unfold Elegido Clases
    dsimp
    omega
  unfold origen
  split <;> omega

theorem sinPar (e : Elegido v) (t : 146 ≤ v) (u : v/2 < L)
    (a : ¬Menor v L H) (i : Nat) (hi : i ≤ H) :
    iterar i (origen v) ≠ iterar i (origen v - 648) := by
  obtain ⟨w,z,r,f⟩ := anterior v e t
  have lado (c : Nat) : Lado (c/2) (origen c) := by
    unfold origen
    split <;> simp [Lado]
  rw [show origen v - 648 = origen w by omega]
  intro igual
  exact a ⟨w,z,r,encuentro u (lado v) (by omega : w/2<L) (lado w)
    (sufijo (n:=i) (fun _ _ _ => by omega))
    (sufijo (n:=i) (fun _ _ _ => by omega)) igual⟩

theorem entradaMenor (v : Nat) :
    ∃ b, 0 < b ∧ b < origen v ∧ T b = origen v := by
  have u : 2 ≤ origen v ∧ origen v % 3 = 2 := by
    unfold origen
    split <;> omega
  refine ⟨(2*origen v-1)/3,by omega,by omega,?_⟩
  unfold T
  split <;> omega

#print axioms sufijo
#print axioms encuentro
#print axioms parInicial
#print axioms cinco
#print axioms anterior
#print axioms sinPar
#print axioms entradaMenor

-- Comparaciones exactas para α, la entropía y el plazo. La estimación
-- de concentración de Weaver y Wren sigue siendo externa.
set_option exponentiation.threshold 20000 in
theorem margenes :
    3^5 < (2:Nat)^8 ∧ 3^6309 < (2:Nat)^10000 ∧
    (10000:Nat)^10000 < 2^9500*6309^6309*3691^3691 ∧
    (99-95)*5*240 = (100:Nat)*48 := by decide +kernel

theorem calendario (h : Nat) : h+5*h/48 ≤ 6*h/5 := by omega

theorem banda (a b : Nat) (h : 5*b < 8*a) :
    5*(b+9*a) < 53*a := by omega

#print axioms margenes
#print axioms calendario
#print axioms banda
end TransferenciaMasa
