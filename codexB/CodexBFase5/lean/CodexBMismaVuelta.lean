import CodexBCortesCopia

/- Codex B · Conservar el árbol ordenado que entra por la cima y
   la pérdida de su líder equivale aquí a copiar todas sus flechas L. -/
namespace CodexBCopia
open Salidas CodexBPrimerExceso CodexBTechoFisico CodexBArbolCima
open CodexBFila CodexBCima CodexBRecorrido CodexBMarcasAltura CodexBCierreCima
variable {b c x y z u v h j : ℕ} {f : ℕ → ℕ}

theorem par (e : Cierra b x) : (b+1)%2=0 := by
  obtain ⟨_,_,a,p,q⟩ := e
  have := altura (x:=a) ⟨⟨_,p⟩,q⟩
  omega

theorem Copia.subida (g : Copia b c f) (p : Zona b y) (l : (b+1)%2=0)
    (s : Sube y z) : Zona b z ∧ Sube (f y) (f z) := by
  induction s with
  | aqui => exact ⟨p,.aqui _⟩
  | @mas y z o _ ih =>
    have d : y≤b := by
      have := tope p
      by_contra! h
      rw [show y=b+1 by omega] at o
      omega
    obtain ⟨q,u⟩ := ih (sigue p d)
    rw [g.paso p d] at u
    exact ⟨q,.mas ((g.dos p).trans o) u⟩

theorem Copia.pico (g : Copia b c f) (p : Zona b y) (e : Cierra b x) :
    Zona b (cima y) ∧ cima (f y)=f (cima y) := by
  obtain ⟨s,t⟩ := correcta y
  obtain ⟨q,u⟩ := g.subida p (par e) s
  exact ⟨q,fin_unico (correcta _).1 u (correcta _).2 ((g.dos q).trans t)⟩

theorem Copia.retiro_final (g : Copia b c f) (e : Cierra b x) (r : Cierra c (f x))
    (t : SaleDeLista b y) : SaleDeLista c (f y) := by
  obtain ⟨_,_,a,v,d⟩ := e
  obtain ⟨_,_,u,w,h⟩ := r
  have q := unico_por_altura t (show SaleDeLista b a from ⟨⟨_,v⟩,d⟩)
  have k := g.cortes.lider g v.2.2.1 v
  rw [g.raiz] at k
  rw [q,dos_lideres k w]
  exact ⟨⟨_,w⟩,h⟩

theorem Copia.flecha (g : Copia b c f) (e : Cierra b x) (r : Cierra c (f x))
    (q : Zona b y) (a : Admite y) : L (f y)=f (L y) := by
  obtain ⟨v,t⟩ := g.pico q e
  have m := (g.admite q).mpr a
  obtain ⟨h,u⟩ := Nat.exists_eq_succ_of_ne_zero (pos v).ne'
  rw [u] at v t
  obtain ⟨j,w⟩ := Nat.exists_eq_succ_of_ne_zero (pos (g.envia v)).ne'
  have s := retiro m (t.trans w)
  have d := retiro a u
  apply unico_por_altura s
  by_cases l : h+1≤b
  · exact g.retiro_interior (queda e a q).2 v l w d
  have := tope v
  have k : h=b := by omega
  subst h
  have k : j=c := by rw [g.raiz] at w;omega
  subst j
  exact g.retiro_final e r d

theorem Copia.vuelta (g : Copia b c f) (e : Cierra b x) (r : Cierra c (f x))
    (a : Admite x) (i : ℕ) :
    L^[i] (f x)=f (L^[i] x) ∧ cima (L^[i] (f x))=f (cima (L^[i] x)) ∧
    (L^[i] (f x)=f x ↔ L^[i] x=x) := by
  have k (n : ℕ) : L^[n] (f x)=f (L^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      exact g.flecha e r (dentro e a _).2.1 (pasos a n).1
  have z := (dentro e a i).2.1
  rw [k]
  exact ⟨rfl,(g.pico z e).2,g.igual z e.2.1⟩

end CodexBCopia

#print axioms CodexBCopia.Copia.pico
#print axioms CodexBCopia.Copia.retiro_final
#print axioms CodexBCopia.Copia.flecha
#print axioms CodexBCopia.Copia.vuelta
