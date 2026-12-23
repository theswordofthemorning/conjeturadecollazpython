import CodexBSaldo

/- Codex B · La fila de primer encuentro y la fila de techo mínimo
   para un mismo origen. El enlace respeta la clase y tiene cota unilateral. -/
namespace CodexBEnlaceFG
open Salidas IgualdadIdentitaria CodexBIdentidad CodexBVisita CodexBFila
open CodexBPrimerExceso CodexBFinito CodexBPermanencia
variable {b x y n m i z : ℕ}

def Enlace (n m : ℕ) : Prop := Fila n ∧ Fila m ∧ G n=CodexBFila.mayor m

theorem punto (p : x≤b) (g : Sale b x y) :
    ∃ i, T (iterar i x)=y ∧ ∀ j≤i, iterar j x≤b := by
  obtain ⟨i,e,w⟩ := hasta g
  cases i with
  | zero =>
    change x=y at e
    have := CodexBPrimerExceso.mayor g
    omega
  | succ i =>
    rw [CodexBVisita.paso] at e
    exact ⟨_,e,fun j h=>w _ (by omega)⟩

/-- El primer sitio exterior, si existe, tiene una sola entrada interior.
    La cita de dos que lo alcanzan ya ocurrió dentro. -/
theorem cita (hx : x≤b) (g : Sale b x y) (l : 0<z) (p : z<x)
    (r : Sale b z y) :
    ∃ i, UnSigno.visita x (iterar i x) ∧ ∀ j≤i, iterar j x≤b := by
  obtain ⟨i,e,w⟩ := punto hx g
  obtain ⟨d,u,h⟩ := punto (p.le.trans hx) r
  have f := CodexBPrimerExceso.mayor g
  have a := w i le_rfl
  have c := h d le_rfl
  have k : iterar d z=iterar i x := by
    unfold T at e u
    split_ifs at e u <;> omega
  exact ⟨i,⟨z,l,p,d,k⟩,w⟩

theorem alternativa (a : ¬Activo b x) (p : 0<x) (l : x≤b) :
    (∀ i, iterar i x≤b) ∨
    (∃ i, UnSigno.visita x (iterar i x) ∧ ∀ j≤i, iterar j x≤b) := by
  by_cases g : ∃ y, Sale b x y
  · obtain ⟨y,h⟩ := g
    have z : ∃ w, 0<w ∧ w<x ∧ Sale b w y := by
      by_contra! q
      exact a ⟨y,p,l,h,q⟩
    obtain ⟨w,u,r,k⟩ := z
    exact Or.inr (cita l h u r k)
  exact Or.inl (acota (fun _ e=>g ⟨_,e⟩))

theorem dentro (a : ¬Activo b x) (p : 0<x) (l : x≤b) (k : Primera x i) :
    ∀ j≤i, iterar j x≤b := by
  rcases alternativa a p l with f|⟨d,g,t⟩
  · exact fun j _=>f j
  have z : i≤d := le_of_not_gt (fun q=>k.2 d q g)
  exact fun _ u=>t _ (u.trans z)

theorem ciclo (a : ¬Activo b x) (l : x≤b) (h : Raices.Minimo x) : ∀ j, iterar j x≤b := by
  rcases alternativa a h.1 l with f|⟨_,⟨_,p,q,_,r⟩,_⟩
  · exact f
  exact False.elim ((h.2 _ p (QuinceMenos.encuentro r.symm)).not_gt q)

theorem hacia (a : Fila n) : ∃! m, Enlace n m := by
  have p := (bien (asociado a)).1
  obtain ⟨m,f,k⟩ := (CodexBFinito.misma_imagen p).mp ⟨_,a,rfl⟩
  exact ⟨m,⟨a,f,k.symm⟩,fun j h=>
    CodexBCorrespondencia.inyectiva h.2.1 f (h.2.2.symm.trans k.symm)⟩

theorem desde (a : Fila m) : ∃! n, Enlace n m := by
  have p := (CodexBFila.cotas a).1
  obtain ⟨n,r,k⟩ := (CodexBFinito.misma_imagen p).mpr ⟨_,a,rfl⟩
  exact ⟨n,⟨r,a,k⟩,fun j h=>CodexBFinito.inyectiva h.1 r (h.2.2.trans k.symm)⟩

theorem identidad (h : Enlace n m) : Identicos n m := by
  obtain ⟨a,f,k⟩ := h
  have c := CodexBVuelta.misma_clase a
  rw [k] at c
  obtain ⟨u,v⟩ := CodexBArbol.identidad f
  exact identicos_trans (identicos_symm c) (identicos_trans u (identicos_symm v))

theorem cota (h : Enlace n m) : m≤4*n := by
  obtain ⟨a,f,k⟩ := h
  have u := (bien (asociado a)).1.1
  have v : G n≤2*n := by have := (bien (asociado a)).2;omega
  have w : ¬Activo (2*n) (G n) := by
    have j := (asociado a).2.2
    have t : n%3=1 := a
    rwa [show 2*n-1+1=2*n by omega] at j
  by_cases e : Empate m
  · obtain ⟨p,y,⟨_,i,r,_⟩,z⟩ := CodexBEmpate.del_empate f e
    rw [←k] at p r
    have j := ciclo w v p i
    rw [r] at j
    unfold clave at z
    split at z <;> omega
  obtain ⟨_,i,p,r⟩ := (baja f).mp ⟨e,k⟩
  have j := dentro w (by omega) v p i le_rfl
  unfold clave at r
  split at r <;> omega

theorem distancia {a b : ℕ} (h : Enlace n m) :
    Identicos (iterar a n) (iterar b m) :=
  identicos_trans (identicos_symm (QuinceMenos.adelante a n))
    (identicos_trans (identidad h) (QuinceMenos.adelante b m))

end CodexBEnlaceFG

#print axioms CodexBEnlaceFG.alternativa
#print axioms CodexBEnlaceFG.dentro
#print axioms CodexBEnlaceFG.hacia
#print axioms CodexBEnlaceFG.desde
#print axioms CodexBEnlaceFG.identidad
#print axioms CodexBEnlaceFG.cota
