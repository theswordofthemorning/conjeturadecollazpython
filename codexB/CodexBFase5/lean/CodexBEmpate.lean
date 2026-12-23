import CodexBEntrada

/- Codex B · Un empate por clase con ciclo, justo en la entrada de su mínimo.
   Los otros miembros de la clase pueden entrar en un punto distinto. -/
namespace CodexBEmpate
open Salidas CodexBIdentidad CodexBVisita CodexBVertice CodexBFila CodexBEntrada
variable {x y a b n : ℕ}

theorem del_empate (h : Fila n) (e : Empate n) :
    Raices.Minimo (mayor n) ∧ ∃ y, Entra (mayor n) y ∧ n=clave y := by
  have f : mayor n=izq n := by unfold Empate at e;unfold mayor;omega
  have g : menor n=mayor n := by unfold Empate at e;unfold mayor menor;omega
  have p : 0<n := by unfold Fila at h;omega
  rcases Nat.mod_two_eq_zero_or_one n with i|i
  · obtain ⟨v,j,k,q,u⟩ := par h i
    obtain ⟨_,_,t,r,w,_,s⟩ := brazos v
    have a : owner (impar n)=mayor n := by omega
    have b : owner n=mayor n := by unfold Empate at e;omega
    have l := reaches (impar n)
    have d := reaches n
    rw [a] at l
    rw [b] at d
    have z := dos_ramales l d (by omega) t r
    exact ⟨by rw [←g,q]; exact CodexBEntrada.minimo z.1 (by omega),
      n/2,z,by unfold EsV at v;unfold clave;split <;> omega⟩
  · obtain ⟨a,b⟩ := impar_fila h i
    have r : mayor n=n := f.trans a
    have z : owner (2*n)=n := (show der n=izq n from Eq.symm e).trans a
    obtain ⟨d,k⟩ := reaches (2*n)
    rw [z] at k
    have t : Periodico n := ⟨d,by rw [CodexBVisita.paso,k];simp [T]⟩
    have s := CodexBEntrada.minimo t p
    rw [←b,g,r] at s
    rw [r]
    exact ⟨s,n,⟨t,0,rfl,by intros;omega⟩,by rw [clave,ite_eq_left (show n%3=1 from h)]⟩

theorem dos_entradas (u : T a=y) (v : T b=y) (w : a≠b) :
    EsV (2*y) ∧ ((a=impar (2*y) ∧ b=2*y) ∨ (b=impar (2*y) ∧ a=2*y)) := by
  unfold T at u v
  unfold EsV impar
  split_ifs at * <;> omega

theorem entra_minimo (m : Raices.Minimo x) (a : Entra x y) :
    Fila (clave y) ∧ Empate (clave y) ∧ mayor (clave y)=x := by
  obtain ⟨p,i,r,s⟩ := a
  have c := cumple m
  unfold Admite at c
  obtain ⟨z,w,g⟩ := anterior p
  cases i with
  | zero =>
    change x=y at r
    subst r
    have t : x%3=1 := by
      have h : x%3≠0 := by
        intro e
        obtain ⟨k,l⟩ := p
        have := trito c.1 k
        rw [l] at this
        contradiction
      omega
    have j := unico_brazo t w
    have d : hits z x := llega g ((shortcut _ _).mpr ⟨0,1,w.symm⟩)
    have f := de_minimo m d
    rw [j] at f
    rw [clave,ite_eq_left t]
    have := (impar_fila (show Fila x from t) c.1).1
    refine ⟨t,?_⟩
    unfold Empate mayor der
    omega
  | succ i =>
    rw [CodexBVisita.paso] at r
    have h : iterar i x≠z := by
      intro e
      exact s i (by omega) (by rw [e];exact g)
    obtain ⟨v,t⟩ := dos_entradas r w h
    have k : Fila (2*y) := by unfold EsV at v;unfold Fila;omega
    have a := de_minimo (y:=iterar i x) m ⟨i,rfl⟩
    have f := de_minimo m (llega g ((shortcut _ _).mpr
      ⟨i+1,1,by rw [CodexBVisita.paso,r]; exact w.symm⟩))
    have l : owner (impar (2*y))=x ∧ owner (2*y)=x := by
      rcases t with ⟨l,j⟩|⟨l,j⟩
      · rw [l] at a
        rw [j] at f
        exact ⟨a,f⟩
      rw [l] at f
      rw [j] at a
      exact ⟨f,a⟩
    have j : clave y=2*y := by unfold EsV at v;unfold clave;split <;> omega
    rw [j]
    refine ⟨k,?_⟩
    obtain ⟨_,u,b,_,d⟩ := par k (by omega)
    unfold Empate mayor
    omega

theorem empate (h : Fila n) :
    (Empate n ∧ mayor n=x) ↔ Raices.Minimo x ∧ ∃ y, Entra x y ∧ n=clave y := by
  constructor
  · rintro ⟨p,rfl⟩
    exact del_empate h p
  rintro ⟨p,y,a,rfl⟩
  exact (entra_minimo p a).2

theorem aparece (m : Raices.Minimo x) :
    (∃ n, Fila n ∧ Empate n ∧ mayor n=x) ↔ Repite x := by
  constructor
  · rintro ⟨n,h,r⟩
    obtain ⟨_,y,⟨p,i,e,_⟩,_⟩ := (empate h).mp r
    exact ⟨i,by rwa [e]⟩
  intro h
  obtain ⟨y,a⟩ := otra_cita h
  exact ⟨_,entra_minimo m a⟩

theorem unico (h : Fila n) (k : Fila b) (e : Empate n) (f : Empate b)
    (g : mayor n=mayor b) : n=b := by
  obtain ⟨_,y,a,r⟩ := del_empate h e
  obtain ⟨_,z,c,s⟩ := del_empate k f
  rw [g] at a
  rw [r,CodexBEntrada.unica a c,s]

end CodexBEmpate

#print axioms CodexBEmpate.del_empate
#print axioms CodexBEmpate.entra_minimo
#print axioms CodexBEmpate.empate
#print axioms CodexBEmpate.aparece
#print axioms CodexBEmpate.unico
