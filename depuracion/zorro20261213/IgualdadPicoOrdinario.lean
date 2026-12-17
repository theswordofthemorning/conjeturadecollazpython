/- La razón 9/2 se alcanza para orígenes arbitrariamente grandes. -/
import PicoOrdinario
namespace IgualdadPicoOrdinario
open Salidas VecinasPrefijo TerminalesHuella TechoTerminal ConexionMarca PicoOrdinario
variable {v z h : Nat}

def Exacta (x M : Nat) :=
  Red M x 1 ∧ (∀ N, Red N x 1 → M≤N) ∧ 2*(iterar 4 x+1)=9*(M+1)

theorem cuatro (a : 0<v) :
    iterar 4 (16*v-1)=81*v-1 ∧ ∀ j, j<4 → iterar j (16*v-1)%2=1 := by
  have b (j : Nat) (w : Nat) (t : 16*v=2^j*w) : iterar j (16*v-1)+1=3^j*w :=
    Triangulo.racha _ _ _ (by omega)
  have h := b 4 v (by omega)
  refine ⟨by omega,?_⟩
  intro j q
  have := b 0 (16*v) (by omega)
  have := b 1 (8*v) (by omega)
  have := b 2 (4*v) (by omega)
  have := b 3 (2*v) (by omega)
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with e|e|e|e <;> subst j <;> omega

theorem exacta (a : 81*v=4*z+1) (l : Copa.Llega z) (r : ∀ i, iterar i z≤z) :
    Exacta (16*v-1) (18*v-1) := by
  obtain ⟨b,g⟩ := cuatro (by omega : 0<v)
  have w : iterar 6 (16*v-1)=z := by
    rw [show 6=4+2 by rfl,sumar,b,show 81*v-1=4*z by omega]
    change T (T (4*z))=z
    unfold T; split <;> split <;> omega
  have t : Cabe (18*v-1) (16*v-1) := by
    intro i n e
    by_cases u : i<4
    · rw [sumar i 2] at e
      have h := PrimeraMarca.formas.mp (show PrimeraMarca.Evento 0 (iterar i (16*v-1)) n from
        ⟨by omega,e⟩)
      have := g i u
      omega
    obtain ⟨j,y⟩ := Nat.exists_eq_add_of_le (by omega : 6≤i+2)
    rw [y,sumar 6,w] at e
    have := r j
    omega
  have p : Copa.Llega (16*v-1) := (Copa.avanza _ 6).mp (by rwa [w])
  refine ⟨(uno (by omega) (by omega)).mpr ⟨p,t⟩,?_,by omega⟩
  intro N q
  have := techo q 4
  omega

theorem dos (h : Nat) : Copa.Llega (2^h) ∧ ∀ i, iterar i (2^h)≤max 2 (2^h) := by
  induction h with
  | zero =>
    have b (i : Nat) : iterar i 1≤2 := by
      induction i with
      | zero => decide
      | succ i ih =>
        rw [sumar i 1]
        change T (iterar i 1)≤2
        unfold T; split <;> omega
    exact ⟨⟨0,rfl⟩,b⟩
  | succ h ih =>
    rw [Nat.pow_succ']
    have v : T (2*2^h)=2^h := by unfold T; split <;> omega
    have l := Nat.pow_pos (n:=h) (by decide : 0<2)
    constructor
    · exact (Copa.avanza _ 1).mp (by change Copa.Llega (T _); rw [v]; exact ih.1)
    rintro (_|i)
    · exact Nat.le_max_right _ _
    rw [iterar,v]
    have := ih.2 i
    omega

theorem serie (j : Nat) : ∃ v, 81*v=4*2^(54*j+25)+1 := by
  induction j with
  | zero => exact ⟨1657009,by decide⟩
  | succ j ih =>
    obtain ⟨v,b⟩ := ih
    rw [show 54*(j+1)+25=54+(54*j+25) by omega,Nat.pow_add]
    exact ⟨2^54*v-222399981598543,by omega⟩

theorem arbitraria (B : Nat) : ∃ x M, B<x ∧ Exacta x M := by
  obtain ⟨v,a⟩ := serie B
  have g := Nat.lt_two_pow_self (n:=54*B+25)
  have p := dos (54*B+25)
  exact ⟨16*v-1,18*v-1,by omega,exacta a p.1 (fun i => by have := p.2 i; omega)⟩

end IgualdadPicoOrdinario
#print axioms IgualdadPicoOrdinario.exacta
#print axioms IgualdadPicoOrdinario.serie
#print axioms IgualdadPicoOrdinario.arbitraria
