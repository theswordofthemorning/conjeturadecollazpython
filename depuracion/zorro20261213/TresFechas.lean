/- Primer grupo, posible adelanto del segundo y encuentro físico. -/
import TramoComun
namespace TramoComun
open Salidas TerminalesHuella ParesRelativos SalidaTerminal
variable {a b z n i j k l r t : Nat}

structure Fechas (a z j k r : Nat) : Prop where
  orden : j≤k
  comun : iterar k a=z
  cuenta : pares a k=r
  previo : ∀ i, i<k → iterar i a≠z
  antes : ∀ i, i<j → ∀ t, Hoja (iterar i a) t → Hoja a t
  medio : ∀ i, i≤k → ∀ t, Hoja (iterar i a) t → Hoja a t ∨ Hoja z t
  aporta : ∀ t, Hoja z t → Hoja (iterar j a) t

theorem corta (n : Nat) : Fechas (24*n+17) (27*n+20) 3 3 1 := by
  obtain ⟨e,c,h,p⟩ := datos (base n)
  have g : iterar 3 (24*n+17)=27*n+20 := by
    rw [sumar 2 1,e]; exact Salidas.paso _ (by omega)
  refine ⟨by omega,g,?_,?_,fun i q => h _ (by omega),?_,fun t w => g.symm ▸ w⟩
  · rw [suma _ 2 1,c,e,pares,pares,if_neg (show (18*n+13)%2≠0 by omega)]
  · intro i q
    by_cases m : i<2
    · exact p i m
    rw [show i=2 by omega,e]; omega
  intro i q t u
  by_cases m : i<3
  · exact .inl (h i (by omega) t u)
  rw [show i=3 by omega,g] at u
  exact .inr u

theorem larga (n : Nat) : Fechas (48*n+35) (27*n+20) 1 4 2 := by
  obtain ⟨e,c,h,p⟩ := datos (alta n)
  have g : T (48*n+35)=72*n+53 := Salidas.paso _ (by omega)
  refine ⟨by omega,?_,?_,?_,?_,?_,?_⟩
  · rw [abrir,g,e]
  · rw [pares,g,c,if_neg (show (48*n+35)%2≠0 by omega)]
  · rintro (_|i) q
    · change 48*n+35≠27*n+20; omega
    rw [abrir,g]
    exact p _ (by omega)
  · intro i q
    rw [show i=0 by omega]; exact fun _ w => w
  · rintro (_|i) q t w
    · exact .inl w
    rw [abrir,g] at w
    exact (puente _).mp (h _ (by omega) t w)
  intro t w
  rw [abrir,g]
  exact (puente _).mpr (.inr w)

theorem anteponer {m : Nat} (q : Quieto z b a l m) (f : Fechas b z j k r) : Fechas a z (l+j) (l+k) (m+r) := by
  obtain ⟨e,c,h,u⟩ := datos q
  have ini := h l (Nat.le_refl _)
  rw [e] at ini
  refine ⟨Nat.add_le_add_left f.orden _,?_,?_,?_,?_,?_,?_⟩
  · rw [sumar,e,f.comun]
  · rw [suma,c,e,f.cuenta]
  · intro i g
    by_cases d : i<l
    · exact u _ d
    rw [show i=l+(i-l) by omega,sumar,e]
    exact f.previo _ (by omega)
  · intro i g t v
    by_cases d : i<l
    · exact h _ (by omega) _ v
    rw [show i=l+(i-l) by omega,sumar,e] at v
    exact ini _ (f.antes _ (by omega) _ v)
  · intro i g t v
    by_cases d : i<l
    · exact .inl (h _ (by omega) _ v)
    rw [show i=l+(i-l) by omega,sumar,e] at v
    exact Or.imp_left (ini _) (f.medio _ (by omega) _ v)
  rw [sumar,e]
  exact f.aporta

theorem reloj (r : Reduce a n) (g : a%3≠0) :
    ∃ d u, Clase n d u ∧ Fechas (T a) (27*n+20) (3*d+(if u=0 then 3 else 1))
      (3*d+u+3) (2*d+u+1) := by
  obtain ⟨_,_,d,u,h,q⟩ := tramo r g
  refine ⟨d,u,h,?_⟩
  rcases show u=0 ∨ u=1 by have := h.1; omega with rfl|rfl
  · exact anteponer q (corta n)
  · rw [Nat.add_assoc (3*d) 1 3,Nat.add_assoc (2*d) 1 1]
    exact anteponer q (larga n)

end TramoComun
#print axioms TramoComun.reloj
