/- Construcción de guiones que alcanzan todos los pesos admitidos desde dos tramos. -/
import CuentaCamaleonas

namespace Camaleonas
open CambiosFantasma
open PuenteFases (peso referencia F)

def Cabe (m q e : Nat) :=
  ∃ cs, Valida cs ∧ cs.length ≤ m ∧ cuenta cs = q ∧ pasos cs = q+e

theorem juntar {m q e n r f : Nat} (a : Cabe m q e) (b : Cabe n r f) :
    Cabe (m+n) (q+r) (e+f) := by
  obtain ⟨as,ha,hm,hq,he⟩ := a
  obtain ⟨bs,hb,hn,hr,hf⟩ := b
  have suma : cuenta (as++bs) = cuenta as + cuenta bs ∧ pasos (as++bs) = pasos as + pasos bs := by
    clear ha hm hq he
    induction as with
    | nil => simp [cuenta,pasos]
    | cons c cs ih => simp [cuenta,pasos,ih.1,ih.2,Nat.add_assoc]
  refine ⟨as++bs,?_,by rw [List.length_append]; omega,by omega,by omega⟩
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact ha c h
  · exact hb c h

theorem uno {q e g : Nat} (hg : g ∈ fases) (h : peso (q+e) g=q) : Cabe 1 q e := by
  by_cases hz : q+e=0
  · have hq : q=0 := by omega
    exact ⟨[],by simp [Valida],by simp,by rw [hq]; rfl,by rw [hz]; rfl⟩
  refine ⟨[⟨q+e,g⟩],?_,by simp,by simp [cuenta,h],by simp [pasos]⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  subst c
  exact ⟨by change 0<q+e; omega,hg⟩

theorem unos (q : Nat) : Cabe 1 q 0 := by
  apply uno (g:=1) (by decide)
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.add_zero,peso,show F 1=1 by rfl]
    simpa using ih

theorem ceros {e : Nat} (he : e ≤ 3) : Cabe 1 0 e := by
  apply uno (g:=136) (by decide)
  exact (show ∀ i : Fin 4, peso (0+i.val) 136=0 by decide) ⟨e,by omega⟩

theorem recortar (l g e : Nat) (he : peso l g+e≤l) :
    ∃ t, t≤peso l g ∧ peso (t+e) g=t := by
  induction l generalizing g e with
  | zero =>
    have hz : e=0 := by omega
    exact ⟨0,by omega,by rw [hz]; rfl⟩
  | succ l ih =>
    by_cases hz : e=0
    · exact ⟨0,by omega,by rw [hz]; rfl⟩
    rw [peso] at he ⊢
    obtain ⟨t,ht,hp⟩ := ih (F g) (e+g%2-1) (by omega)
    refine ⟨t+g%2,by omega,?_⟩
    rw [show t+g%2+e=(t+(e+g%2-1))+1 by omega,peso,hp]

def tope (q : Nat) := 3+4*(q/7)+(if q%7<3 then 0 else 1)
def fase (q : Nat) := if q%7<3 then 136 else 82

theorem llenar (q : Nat) : fase q ∈ fases ∧ peso (q+tope q) (fase q)=q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases h : q<7
    · exact (show ∀ i : Fin 7, fase i.val ∈ fases ∧ peso (i.val+tope i.val) (fase i.val)=i.val by
        decide +kernel) ⟨q,h⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    subst q
    obtain ⟨hg,hp⟩ := ih k (by omega)
    have ha : fase (7+k)=fase k := by unfold fase; rw [show (7+k)%7=k%7 by omega]
    have hb : tope (7+k)=4+tope k := by
      unfold tope
      rw [show (7+k)%7=k%7 by omega]
      omega
    have hc : referencia 11 (fase k)=fase k ∧ peso 11 (fase k)=7 := by
      unfold fase
      split <;> decide +kernel
    rw [ha,hb,show 7+k+(4+tope k)=11+(k+tope k) by omega,vuelta,hc.1,hc.2,hp]
    exact ⟨hg,rfl⟩

theorem dos {q e : Nat} (he : e ≤ 6+extra q) : Cabe 2 q e := by
  obtain ⟨hg,hp⟩ := llenar q
  by_cases h : e≤tope q
  · obtain ⟨t,ht,hw⟩ := recortar (q+tope q) (fase q) e (by omega)
    have ha := juntar (uno hg hw) (unos (q-t))
    rwa [show t+(q-t)=q by omega,Nat.add_zero] at ha
  by_cases hh : e≤tope q+3
  · have ha := juntar (uno hg hp) (ceros (e:=e-tope q) (by omega))
    rwa [show tope q+(e-tope q)=e by omega,Nat.add_zero] at ha
  have hr : q%7=6 ∧ e=4*(q/7)+8 := by
    unfold extra at he
    unfold tope at hh
    split at hh <;> omega
  obtain ⟨hs,hw⟩ := llenar (q-3)
  have ha := juntar (uno hs hw) (uno (q:=3) (e:=4) (g:=82) (by decide) (by decide))
  have ht : tope (q-3)+4=e := by
    unfold tope
    split <;> omega
  rwa [show q-3+3=q by omega,ht] at ha

theorem construir {m q e : Nat} (hm : 2≤m) (he : e≤3*m+extra q) : Cabe m q e := by
  induction m using Nat.strongRecOn generalizing e with
  | ind m ih =>
    by_cases h : m=2
    · subst m
      exact dos he
    have ha := juntar (ih (m-1) (by omega) (e:=e-3) (by omega) (by omega))
      (ceros (e:=min e 3) (by omega))
    rwa [show m-1+1=m by omega,Nat.add_zero,show e-3+min e 3=e by omega] at ha

#print axioms llenar
#print axioms dos
#print axioms construir
end Camaleonas
