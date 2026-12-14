/- Equivalencia sin supuestos externos y localización de los posibles contraejemplos. -/
import PerfilMaximos

namespace Camaleonas
open Salidas TresUnos Copa

def Universal := ∀ x : Nat, 0<x → Llega x

def CrecenCortes :=
  ∀ A : Nat, ∃ K : Nat, ∀ u q d w c b e f k a y : Nat,
    Escalon u q d w c b e f → K≤k → Perfil u q d c b k a y →
    2^a*A < 3^(peso a y)*y

theorem plazo_acotado (hu : Universal) (A : Nat) :
    ∃ N, ∀ x, 0<x → x≤A → ∃ i, i≤N ∧ iterar i x=1 := by
  induction A with
  | zero => exact ⟨0,fun x hx ha => by omega⟩
  | succ A ih =>
    obtain ⟨N,hn⟩ := ih
    obtain ⟨t,ht⟩ := hu (A+1) (by omega)
    refine ⟨N+t,?_⟩
    intro x hx ha
    by_cases he : x=A+1
    · exact ⟨t,by omega,by rw [he,ht]⟩
    obtain ⟨i,hi,hh⟩ := hn x hx (by omega)
    exact ⟨i,by omega,hh⟩

theorem dos_ultimos {u q d w c b e f k a y : Nat} (he : Escalon u q d w c b e f)
    (hp : Perfil u q d c b k a y) (t : Nat) (ht : t+2=u*k) :
    peso 2 (iterar t y)=2 := by
  have hk := hp.escala
  have ha := hp.superior
  have hs : a≤t := by cases he <;> omega
  have := hp.final_alto t hs (by omega)
  have hh := InicioTernario.peso_suma t 2 y
  rw [ht,hp.objetivo] at hh
  have := Dirigir.peso_le 2 (iterar t y)
  cases he <;> omega

theorem sin_uno_en_corte {u q d w c b e f k a y i : Nat} (he : Escalon u q d w c b e f)
    (hp : Perfil u q d c b k a y) (hi : i+2≤k) : iterar i (iterar a y) ≠ 1 := by
  intro hz
  have ha := hp.superior
  have hs : a+i+2≤u*k := by cases he <;> omega
  let t := u*k-2
  have ht : t+2=u*k := by unfold t; omega
  have hh := dos_ultimos he hp t ht
  have hv : iterar t y=1 ∨ iterar t y=2 := by
    have ht' : a+i+(t-(a+i))=t := by omega
    rw [←ht',sumar,sumar,hz]
    exact (ciclo_chico _).1
  rcases hv with h|h <;> rw [h] at hh <;> revert hh <;> decide

theorem crecimiento_necesario (hu : Universal) : CrecenCortes := by
  intro A
  obtain ⟨N,hn⟩ := plazo_acotado hu A
  refine ⟨N+2,?_⟩
  intro u q d w c b e f k a y he hk hp
  apply Nat.lt_of_not_ge
  intro hh
  have hv := (corte_acotado (bajos_de_franja hp.inicio)).mpr hh
  have hy : 0<y := by have := hp.unidad; omega
  obtain ⟨i,hi,hz⟩ := hn _ (CambiosFantasma.positivo hy a) hv
  exact sin_uno_en_corte he hp (by omega : i+2≤k) hz

theorem testigos_fijos (hn : ¬Universal) :
    ∃ x u q d w c b e f, x%3≠0 ∧ ¬Llega x ∧ Escalon u q d w c b e f ∧
      ∀ K : Nat, ∃ k a y, K≤k ∧ Perfil u q d c b k a y ∧ iterar a y=x ∧
        3^(w*k)*y≤2^(d*k+4*k/5) := by
  have h : ∃ n, 0<n ∧ ¬ Llega n := by
    apply Classical.byContradiction
    intro hs
    exact hn (fun n hh => Classical.byContradiction (fun h => hs ⟨n,hh,h⟩))
  obtain ⟨n,hp,hl⟩ := h
  obtain ⟨t,_,ht,_⟩ := TresNiveles.unidad hp
  have hu : ¬ Llega (iterar t n) := fun he => hl ((Copa.avanza n t).mp he)
  obtain ⟨u,q,d,w,c,b,e,f,B,he,hs,hb⟩ := elegir_escalon (CambiosFantasma.positivo hp t) hu
  exact ⟨_,_,_,_,_,_,_,_,_,ht,hu,he,perfil_arbitrario he ht hs hb⟩

theorem equivalente_cortes : Universal ↔ CrecenCortes := by
  refine ⟨crecimiento_necesario,fun hc => ?_⟩
  apply Classical.byContradiction
  intro hn
  obtain ⟨x,u,q,d,w,c,b,e,f,_,_,he,hs⟩ := testigos_fijos hn
  obtain ⟨K,hk⟩ := hc x
  obtain ⟨k,a,y,ht,hp,hy,_⟩ := hs K
  have ha := hk u q d w c b e f k a y he ht hp
  have hb := (Dirigir.producto a y).1
  rw [hy] at hb
  exact Nat.not_lt_of_le hb ha

#print axioms dos_ultimos
#print axioms testigos_fijos
#print axioms equivalente_cortes
end Camaleonas
