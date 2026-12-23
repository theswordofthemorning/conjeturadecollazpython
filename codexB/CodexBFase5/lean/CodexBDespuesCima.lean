import CodexBCierreCima

/- Codex B · Si el máximo del tramo aún no cierra la vuelta hay
   un visitante de ese máximo tan pequeño como el final del tramo. -/
namespace CodexBDespuesCima
open Salidas CodexBFila CodexBPrimerExceso CodexBPermanencia CodexBMarcasAltura
open CodexBRecorrido CodexBRayo CodexBEntrada IgualdadIdentitaria CodexBRegreso
variable {x y a b s m u d i j k : ℕ}

def Tope (x k b i : ℕ) := i≤k ∧ iterar i x=b+1 ∧ ∀ j≤k, iterar j x≤b+1

theorem maximo (p : Admite x) (l : 0<k) : ∃ b i, x≤b ∧ Tope x k b i := by
  obtain ⟨i,h,t⟩ := Finset.exists_max_image (Finset.range (k+1)) (fun j=>iterar j x)
    ⟨0,by simp⟩
  have c : T x≤iterar i x := t 1 (Finset.mem_range.mpr (by omega))
  have u := (CodexBCima.crece p.1).1
  obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero (show iterar i x≠0 by omega)
  exact ⟨b,i,by omega,by simpa using h,e,fun j r=>
    (t j (Finset.mem_range.mpr (by omega))).trans (by omega)⟩

theorem entrada (h : Tope x k b i) : Sale b x (b+1) := by
  obtain ⟨z,r⟩ := cruza (show b<iterar i x by rw [h.2.1];omega)
  obtain ⟨j,t,p⟩ := hasta r
  have u : j≤i := by
    by_contra! g
    have l := p _ g
    rw [h.2.1] at l
    omega
  have e := h.2.2 j (u.trans h.1)
  rw [t] at e
  rwa [show b+1=z by have := CodexBPrimerExceso.mayor r;omega]

theorem continuacion (h : Tope x k b i) (r : Sale (b+1) (b+1) s) :
    Sale (b+1) (iterar k x) s := by
  have g (j : ℕ) (l : j≤k-i) : iterar j (b+1)≤b+1 := by
    rw [←h.2.1,←sumar]
    exact (h.2.2 (i+j) (by have := h.1;omega)).trans h.2.1.ge
  have t := tras (i:=k-i) (fun j l=>g j l.le) r
  rw [←h.2.1,←sumar,Nat.add_sub_of_le h.1] at t
  rwa [h.2.1] at t

theorem limite (l : x≤b) (h : Tope x k b i) (p : Lider b (b+1) a)
    (v : ¬Cierra b x) (t : 0<y) (f : iterar d y=iterar k x)
    (c : ∀ j<d, iterar j y≤b+1) : a≤y := by
  by_contra! m
  apply v
  refine ⟨l,entrada h,a,p,?_⟩
  rintro ⟨s,_,_,r,w⟩
  have u := continuacion h (CodexBPrimerExceso.despues p.2.2.1 (by omega) r)
  rw [←f] at u
  exact w y t m (desde c u)

theorem disyuntiva (p : Admite x) (l : x≤b) (h : Tope x k b i) :
    Cierra b x ∨ ∃ a, 0<a ∧ a≤iterar k x ∧ Sale b a (b+1) := by
  by_cases v : Cierra b x
  · exact Or.inl v
  obtain ⟨a,r,_⟩ := lider (by have := p.1;omega) l (entrada h)
  have t := BasesPadres.positivo k x (by have := p.1;omega)
  exact Or.inr ⟨a,r.1,limite l h r v t (d:=0) rfl (by intros;omega),r.2.2.1⟩

theorem vuelve_hasta (a : Raices.Minimo m) (p : Admite x)
    (low : m<x) (f : iterar k x=T m) : Vuelve x := by
  have eq := (CodexBIdentidad.shortcut m x).mpr ⟨1,k,f.symm⟩
  have q := (cumple a).1
  have r := p.1
  have l := a.2 _ (by omega) eq
  by_contra z
  have libre := fuga.mp ((en_clase a p eq).mp z).1
  have d : 0<k := by
    by_contra! h
    rw [show k=0 by omega,iterar] at f
    have := (CodexBCima.crece q).2
    have := p.2
    omega
  obtain ⟨b,i,u,h⟩ := maximo p d
  obtain ⟨y,j,_⟩ := lider (by omega) u (entrada h)
  have v := limite u h j (fun g=>z (cierre p g)) a.1 (d:=1) f.symm
    (by intro n w;rw [show n=0 by omega,iterar];omega)
  obtain ⟨e,s,_⟩ := hasta j.2.2.1
  have ym : y=m := le_antisymm v (a.2 y j.1 (by
    apply (CodexBIdentidad.shortcut _ _).mpr
    refine ⟨1,e+(k-i),?_⟩
    rw [sumar,s,←h.2.1,←sumar,Nat.add_sub_of_le h.1,f];rfl))
  subst y
  have w : iterar (e+(k-i)) m=iterar 1 m := by
    rw [sumar,s,←h.2.1,←sumar,Nat.add_sub_of_le h.1,f];rfl
  have len : e+(k-i)=1 := libre w
  have one : e=1 := by
    by_contra! g
    rw [show e=0 by omega,iterar] at s
    omega
  have big : T m=b+1 := by rw [one] at s;exact s
  have h' : T x≤b+1 := h.2.2 1 d
  have mx : m=x := by unfold T at big h';split_ifs at big h' <;> omega
  omega

end CodexBDespuesCima

#print axioms CodexBDespuesCima.maximo
#print axioms CodexBDespuesCima.disyuntiva
#print axioms CodexBDespuesCima.vuelve_hasta
