import CodexBInversaLocal

/- Codex B · El orden de las copias se lee por precio en el centro.
   Un tramo de L que no llegue a la raíz pasa entero a la ley local. -/
namespace CodexBOrdenLocal
open Filter Salidas Reinicios CodexBEntorno CodexBCima CodexBEntrada CodexBRecorrido CodexBFila
open CodexBProyectar CodexBArbolCima CodexBFlechaAfin CodexBPrimerExceso CodexBCopia
open CodexBAristaLocal CodexBLimiteL CodexBPrecioTecho CodexBOrdenPrecio
variable {x y z b c X Y Z p H A a e i j : ℕ} {f : ℕ → ℕ}

theorem pendientes (g : Enlaza x y a e) :
    ∃ i j, iterar i x=iterar j y ∧ 2^j*3^peso i x*a=2^i*3^peso j y*e := by
  obtain ⟨i,j,t⟩ := g
  have r : iterar i x=iterar j y := by simpa using t 0
  have v := t (2^i*2^j)
  rw [mul_left_comm a (2^i),mul_comm (2^i) (2^j),mul_left_comm e (2^j),
    (alzar _ _ _).1,(alzar _ _ _).1,r] at v
  refine ⟨i,j,r,?_⟩
  linarith only [Nat.add_left_cancel v]

theorem compara (p : 0<y) (w : Enlaza x y a e) (l : 0<a)
    (u : ∀ t, 0<t → y+e*t<x+a*t) : Antes y x := by
  obtain ⟨i,j,h,v⟩ := pendientes w
  have b : e≤a := by
    by_contra! g
    have f := Nat.mul_le_mul_right (x+1) g
    rw [Nat.succ_mul] at f
    have t := u (x+1) (by omega)
    omega
  refine ⟨p,j,i,h.symm,?_⟩
  rcases b.eq_or_lt with r|r
  · rw [r] at v u
    exact .inr ⟨Nat.eq_of_mul_eq_mul_right l v,by have := u 1 (by decide);omega⟩
  exact .inl (Nat.lt_of_mul_lt_mul_right (a:=a) (v.trans_lt
    (Nat.mul_lt_mul_of_pos_left r (by positivity))))

theorem menor (g : Datos b p H A) (s : Punto b p H A X x a)
    (v : Punto b p H A Y y e) (m : Y<X) (q : Admite Y) : Antes y x := by
  refine compara (by have := (v.admite.mp q).1;omega) (s.enlace v) s.suave.pos ?_
  rintro (_|t) l
  · omega
  obtain ⟨f,r,w⟩ := copiar g t
  rw [←v.formula w,←s.formula w]
  exact lt_of_not_ge (fun h=>m.not_ge ((r.orden s.zona v.zona).mp h))

theorem tramo (g : Copia b c f) (q : Zona b Y) (u : Admite Y)
    (l : ∀ j < i, cima (L^[j] Y)≤b) :
    Zona b (L^[i] Y) ∧ L^[i] (f Y)=f (L^[i] Y) := by
  induction i with
  | zero => exact ⟨q,rfl⟩
  | succ i ih =>
    obtain ⟨s,t⟩ := ih (fun j h=>l j (by omega))
    have p := (pasos u i).1
    have w := l i (by omega)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' L _ (f Y),t]
    exact ⟨(unidos p w).mp s,dentro g s p w⟩

theorem lleva (g : Datos b p H A) (s : Punto b p H A X x a)
    (v : Punto b p H A Y y e) (q : Admite Y) (h : L^[i] Y=X)
    (l : ∀ j < i, cima (L^[j] Y)≤b) : limite^[i] y=x := by
  apply (iterada y i).unico
  refine ⟨e,a,v.suave,s.suave,v.enlace s,?_⟩
  rintro (_|t) u
  · omega
  obtain ⟨f,r,w⟩ := copiar g t
  rw [←v.formula w,←s.formula w,(tramo r v.zona q l).2,h]

end CodexBOrdenLocal

#print axioms CodexBOrdenLocal.pendientes
#print axioms CodexBOrdenLocal.menor
#print axioms CodexBOrdenLocal.lleva
