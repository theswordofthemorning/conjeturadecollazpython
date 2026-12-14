/- Separación de orígenes por los lugares donde difiere el ordinal del impar. -/
import RangosCamaleonas
namespace Camaleonas
open Salidas TresUnos CadenaDeCortes

def brecha (x y : Nat) := ((x:Int)-y).natAbs

def Representa (h t x y : Nat) (xs : List Termino) :=
  Cadena xs t ∧ suma xs=saldo h t x y ∧ precio xs=brecha x y ∧
  xs.length=1+2*diferencias t x y ∧ ∀ z ∈ xs, z.t≤h ∧ z.q≤h

theorem enlace_saldo {h t x y : Nat} {xs : List Termino}
    (ht : t≤h) (hd : Distintas h x y) (hs : suma xs=saldo h t x y) :
    Enlace xs t := by
  have hn := saldo_no_nulo ht hd
  refine ⟨fun he => ?_,fun _ => ?_⟩
  · rw [he] at hs
    exact False.elim (hn hs.symm)
  · rw [hs]
    exact ⟨hn, Int.dvd_mul_right _ _⟩

theorem inicial {h x y : Nat} (hd : Distintas h x y) :
    Representa h 0 x y [⟨0,h,(x:Int)-y⟩] := by
  have hs : suma [⟨0,h,(x:Int)-y⟩]=saldo h 0 x y := by
    simp [suma,valor,saldo,peso,iterar,Int.mul_sub]
  have hn := persistir (Nat.zero_le h) hd
  simp [Distintas,iterar,peso] at hn
  have hc : Cadena [] 0 := by
    refine ⟨⟨fun _ => rfl,by simp⟩,?_⟩
    intro a z b he
    simp at he
  refine ⟨anadir (xs:=[]) (z:=⟨0,h,(x:Int)-y⟩) hc
    (enlace_saldo (Nat.zero_le h) hd hs),hs,?_,rfl,?_⟩
  · simp [precio,factor,brecha]
    omega
  · simp

def ficha (h t x : Nat) : Termino :=
  ⟨t,h-peso (t+1) x,(iterar t x%2 : Nat)⟩

def opuesta (z : Termino) : Termino := ⟨z.t,z.q,-z.a⟩

theorem aporte_ficha (h t x : Nat) : valor (ficha h t x)=(2:Int)^t*aporte h t x := by
  unfold valor ficha aporte
  rw [Int.natCast_mul,Int.natCast_pow,Int.mul_assoc]
  rfl

theorem anexar_corte {h t l x y : Nat} {xs : List Termino} {u v : Termino}
    (ht : t+l≤h) (hd : Distintas h x y) (hc : Cadena xs t) (hs : suma xs=saldo h t x y)
    (hu : u.t=t) (hv : v.t=t) (hn : suma xs+valor u ≠ 0)
    (he : suma xs+valor u+valor v=saldo h (t+l) x y) :
    Cadena (xs++[u]++[v]) (t+l) ∧ suma (xs++[u]++[v])=saldo h (t+l) x y := by
  have hi : Enlace (xs++[u]) t := by
    refine ⟨by simp,fun _ => ?_⟩
    rw [show suma (xs++[u])=suma xs+valor u by simp [suma]]
    refine ⟨hn,Int.dvd_add ?_ ?_⟩
    · rw [hs]; exact Int.dvd_mul_right _ _
    · unfold valor
      rw [hu,Int.mul_assoc]
      exact Int.dvd_mul_right _ _
  have h₁ := anadir (z:=u) (by rw [hu]; exact hc) hi
  have hh : suma (xs++[u]++[v])=saldo h (t+l) x y := by
    rw [←he]; simp [suma,Int.add_assoc]
  have h₂ := enlace_saldo ht hd hh
  exact ⟨anadir (z:=v) (by rw [hv]; exact h₁) h₂,hh⟩

theorem agregar_par {h t x y : Nat} {xs : List Termino} {u v : Termino}
    (ht : t<h) (hd : Distintas h x y) (hr : Representa h t x y xs)
    (hm : marca t x ≠ marca t y) (hu : u.t=t) (hv : v.t=t) (ha : u.q≤h) (hb : v.q≤h)
    (hf : factor u=1) (hg : factor v=1)
    (hn : suma xs+valor u ≠ 0)
    (he : suma xs+valor u+valor v=saldo h (t+1) x y) :
    Representa h (t+1) x y (xs++[u]++[v]) := by
  obtain ⟨hc,hs,hp,hl,hcota⟩ := hr
  obtain ⟨h₁,h₂⟩ := anexar_corte ht hd hc hs hu hv hn he
  refine ⟨h₁,h₂,?_,?_,?_⟩
  · simp [precio,List.prod_append,hf,hg] at hp ⊢
    exact hp
  · simp only [List.length_append,List.length_singleton,hl,diferencias,if_neg hm]
    omega
  · intro z hz
    simp only [List.mem_append,List.mem_singleton] at hz
    rcases hz with (hz|rfl)|rfl
    · exact hcota z hz
    · omega
    · omega

theorem expresar {h x y : Nat} (hd : Distintas h x y) (t : Nat) (ht : t≤h) :
    ∃ xs, Representa h t x y xs := by
  induction t with
  | zero => exact ⟨_,inicial hd⟩
  | succ t ih =>
    obtain ⟨xs,hr⟩ := ih (by omega)
    by_cases hm : marca t x=marca t y
    · obtain ⟨hc,hs,hp,hl,hh⟩ := hr
      have hs' : suma xs=saldo h (t+1) x y := by
        rw [evolucion ht,iguales hm,Int.sub_self,Int.mul_zero,Int.add_zero,hs]
      exact ⟨xs,⟨enlace_saldo ht hd hs',hc.2⟩,hs',hp,by rw [diferencias,if_pos hm,Nat.add_zero,hl],hh⟩
    let u := ficha h t x
    let v := opuesta (ficha h t y)
    have ha : u.q≤h := Nat.sub_le _ _
    have hb : v.q≤h := Nat.sub_le _ _
    have hf : factor u=1 := by unfold factor u ficha; simp; omega
    have hg : factor v=1 := by unfold factor v opuesta ficha; simp; omega
    have hu : valor u=(2:Int)^t*aporte h t x := aporte_ficha _ _ _
    have hv : valor v= -((2:Int)^t*aporte h t y) := by
      rw [←aporte_ficha]
      unfold valor v opuesta
      simp only [Int.mul_neg]
    have he : suma xs+valor u+valor v=saldo h (t+1) x y := by
      rw [hu,hv,evolucion ht,hr.2.1,Int.mul_sub]
      omega
    have hn : suma xs≠0 := by rw [hr.2.1]; exact saldo_no_nulo (by omega) hd
    by_cases hz : suma xs+valor u=0
    · have h₁ : 0≤valor u := by
        rw [hu]
        exact Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.natCast_nonneg _)
      have h₂ : valor v≤0 := by
        rw [hv]
        exact Int.neg_nonpos_of_nonneg (Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.natCast_nonneg _))
      exact ⟨_,agregar_par (u:=v) (v:=u) ht hd hr hm rfl rfl hb ha hg hf (by omega) (by omega)⟩
    exact ⟨_,agregar_par (u:=u) (v:=v) ht hd hr hm rfl rfl ha hb hf hg hz he⟩

theorem separacion {h x y D r K : Nat}
    (he : Estimacion (1+2*D) r K) (hr : 4*(1+2*D)≤r)
    (hd : Distintas h x y) (hc : diferencias h x y≤D) :
    2^((r-4*(1+2*D))*h) ≤ K^(1+2*D) * (brecha x y)^r := by
  obtain ⟨xs,hs,_,hp,hl,hz⟩ := expresar hd h (Nat.le_refl _)
  rw [←hp]
  exact precio_total he hr hs (by omega) hz

#print axioms expresar
#print axioms separacion
end Camaleonas
