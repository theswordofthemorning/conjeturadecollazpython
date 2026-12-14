/- Una sucesión dentro de la ventana corta con relojes no acotados. -/
import FranjaVeinte
namespace PuentesP
open Salidas SieteRelojes Fuego

def hLargo := 3*2^54+4894
def ciclo17 : List Nat := [17,25,37,55,82,41,61,91,136,68,34]
def ciclo7 : List Nat := [5,7,10]

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem entrada_larga : (huella 441 hLargo).1 ∈ ciclo17 ∧ maximo 441 hLargo<2^78 :=
  by decide +kernel

theorem entradas : ∀ k : Fin 7, (huella 441 (origen hLargo (k.val+1))).1 ∈ ciclo7 ∧
    maximo 441 (origen hLargo (k.val+1)) < 2^78 := by decide +kernel

theorem cerrado_lista {h : Nat} {c : List Nat} (hc : ∀ a ∈ c, U a ∈ c)
    (hh : h ∈ c) (i : Nat) : (huella i h).1 ∈ c := by
  induction i generalizing h with
  | zero => exact hh
  | succ i ih => exact ih (hc h hh)

theorem despues {h e : Nat} {c : List Nat} (hc : ∀ a ∈ c, U a ∈ c)
    (hh : (huella e h).1 ∈ c) (i : Nat) : (huella e (huella i h).1).1 ∈ c := by
  have he := cerrado_lista hc hh i
  have hs : (huella (e+i) h).1 ∈ c := by rw [partir]; exact he
  rw [Nat.add_comm,partir] at hs
  exact hs

theorem limitado {h e : Nat} {c : List Nat} (hc : ∀ a ∈ c, U a ∈ c)
    (hl : ∀ a ∈ c, a<2^78) (hh : (huella e h).1 ∈ c ∧ maximo e h<2^78)
    (i : Nat) : (huella i h).1<2^78 := by
  by_cases hi : i≤e
  · exact Nat.lt_of_le_of_lt (acotar h hi) hh.2
  rw [show i=e+(i-e) by omega,partir]
  exact hl _ (cerrado_lista hc hh.1 _)

theorem residuos {z u v m a b : Nat} (hu : u<m) (hv : v<m)
    (ha : z+u=a*m) (hb : z+v=b*m) : u=v := by
  have he : u%m=v%m := Nat.mod_eq_mod_iff.mpr ⟨b,a,by omega⟩
  rwa [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] at he

theorem separacion {y z e : Nat} (i j : Nat)
    (hy : (huella e y).1 ∈ ciclo17 ∧ maximo e y<2^78)
    (hz : (huella e z).1 ∈ ciclo7 ∧ maximo e z<2^78) :
    (huella i y).1 < 2^78 ∧ (huella j z).1 < 2^78 ∧
    (huella i y).1 ≠ (huella j z).1 := by
  have hc : ∀ a ∈ ciclo17, U a ∈ ciclo17 := by decide
  have hp : ∀ a ∈ ciclo7, U a ∈ ciclo7 := by decide
  refine ⟨limitado hc (by decide) hy i,limitado hp (by decide) hz j,?_⟩
  intro eq
  have hu := despues hc hy.1 i
  rw [eq] at hu
  have hf : ∀ a ∈ ciclo17, a ∉ ciclo7 := by decide
  exact hf _ hu (despues hp hz.1 j)

theorem prefijo_largo {x A t i j d : Nat} (hx : x+hLargo=2^A*t)
    (ht : 2^78≤t) (hd : 1≤d) (hu : d≤7) (hi : i≤A) (hj : j≤A) :
    iterar i x≠iterar j (destino x d) := by
  intro he
  have hg := entradas ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel hd] at hg
  obtain ⟨li,lj,hne⟩ := separacion i j entrada_larga hg
  have div (r : Nat) (hr : r≤A) : x+hLargo=2^r*(2^(A-r)*t) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le hr,hx]
  have ha := imitar i hLargo x _ (div i hi)
  have hb := visitante (d:=d) (datos (e:=j) (h:=origen hLargo d)
      (b:=(huella j (origen hLargo d)).1) (s:=(huella j (origen hLargo d)).2) rfl)
    (forma (h:=hLargo) (d:=d) (by decide)) (by decide) (div j hj)
  rw [he,←Nat.mul_assoc] at ha
  rw [←Nat.mul_assoc] at hb
  exact hne (residuos (Nat.lt_of_lt_of_le li ht) (Nat.lt_of_lt_of_le lj ht) ha hb)

#print axioms entrada_larga
#print axioms entradas
#print axioms prefijo_largo

def factorLargo := 27*2^78+3

theorem parametro (n : Nat) (hn : 0<n) :
    ∃ t, 0<t ∧ ¬2^(ancho 4894) ∣ t ∧ 2^(6*n)*factorLargo=27*t+3 := by
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    induction k with
    | zero => exact ⟨64*2^78+7,by decide,by decide,by decide⟩
    | succ k ih =>
      obtain ⟨t,ht,_,he⟩ := ih
      refine ⟨64*t+7,by omega,?_,?_⟩
      · change ¬2 ∣ 64*t+7
        omega
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_right_comm,he]
      omega

theorem persiste_corta (n : Nat) (hn : 0<n) :
    ∃ x, x+hLargo=2^(54+6*n)*factorLargo ∧ x%27=20 ∧ Corta x ∧
      ¬Profunda x ∧ ¬Exceso x ∧
      ∀ d i j, 1≤d → d≤7 → i≤54+6*n → j≤54+6*n →
        iterar i x≠iterar j (destino x d) := by
  obtain ⟨t,ht,ho,he⟩ := parametro n hn
  let x := Nucleo 4894 t
  have hf : 4894 ∈ formas := by decide
  obtain ⟨hx,hr,_⟩ := inicio hf ht
  have hv : Corta x := ⟨4894,t,0,hf,ht,ho,by decide,(Dirigir.destino_cero _).symm⟩
  have hex : x+hLargo=2^(54+6*n)*factorLargo := by
    rw [show x+hLargo=x+4894+3*2^54 by unfold hLargo; omega,
      hx,Nat.pow_add,Nat.mul_assoc,he,Nat.mul_add,Nat.mul_comm (2^54) 3]
  refine ⟨x,hex,hr,hv,?_,sin_exceso hv,?_⟩
  · rintro ⟨b,hh,hs⟩
    exact disjunta (incluida hv) hh (Nat.dvd_trans (by decide : 2^54 ∣ 2^68) hs)
  intro d i j hd hu hi hj
  exact prefijo_largo hex (by decide) hd hu hi hj

#print axioms parametro
#print axioms persiste_corta
end PuentesP
