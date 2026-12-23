import CodexBLimiteL

/- Codex B · La flecha inversa se obtiene en el mismo árbol.
   Su cima da la altura exacta de retiro en toda una progresión. -/
namespace CodexBInversaLocal
open Filter CodexBEntorno CodexBCima CodexBEntrada CodexBRecorrido CodexBFila
open CodexBProyectar CodexBBajada CodexBFlechaAfin CodexBPrimerExceso
open CodexBAristaLocal CodexBCimaAfin CodexBLimiteL CodexBPermanentePrecio
variable {x y z b X : ℕ}

theorem anterior (p : Admite X) (l : X≤b) (u : ¬Activo b X) :
    ∃ Y, Admite Y ∧ L Y=X ∧ cima Y≤b := by
  obtain ⟨Y,e⟩ := (previo p).mpr (fun w=>u (w _ l))
  have h : Admite Y := by
    by_contra g
    have t : L Y=Y := ite_eq_right g
    exact g ((t.symm.trans e).symm ▸ p)
  refine ⟨Y,h,e,?_⟩
  by_contra! v
  obtain ⟨k,w⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : cima Y≠0)
  have a := (retiro h w).1
  rw [e] at a
  exact u (activo a l (by omega))

theorem sobre (p : Admite x) (r : ¬Permanente x) :
    ∃ y, Admite y ∧ limite y=x := by
  by_cases s : Repite x
  · obtain ⟨X,_,_,_,_,_,_,u,l,g,h,v,w⟩ := CodexBBaseLocal.ciclo p s
    have e := cierra v h.zona l
    obtain ⟨i,q⟩ := CodexBMarcasAltura.cierre u e
    have z := (CodexBCierreCima.dentro e u i).2.1
    obtain ⟨y,a,m⟩ := proyecta g z
    have o := (pasos u i).1
    obtain ⟨_,t⟩ := CodexBAristaLocal.cierre g h.zona l v w z o
    rw [Function.iterate_succ_apply'] at q
    exact ⟨y,m.admite.mp o,(regular y).unico
      (proyectada m (by rw [q];exact h) t)⟩
  have px : 0<x := by have := p.1;omega
  obtain ⟨C,j,t⟩ := acotado px r
  obtain ⟨X,_,_,_,_,_,u,_,g,h,l,v⟩ := CodexBBaseLocal.fuga p s C
    (P:=fun z=>¬Activo (C*z) z) (t C le_rfl)
  obtain ⟨Y,q,e,d⟩ := anterior u (Nat.le_mul_of_pos_left _ j) v
  have m := d.trans l
  have z := (unidos q m).mpr (e.symm ▸ h.zona)
  obtain ⟨y,a,o⟩ := proyecta g z
  exact ⟨y,o.admite.mp q,(regular y).unico
    (proyectada o (by rw [e];exact h) (interior g z q m).2)⟩

def Retiro (x b : ℕ) := ∃ k, b=k+1 ∧ SaleDeLista k x

theorem retirado (p : Admite x) : Retiro (L x) (cima x) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (by have := (es_cima p.1).1;omega : cima x≠0)
  exact ⟨k,e,retiro p e⟩

theorem altura (p : Admite y) (v : limite y=x) :
    ∃ a b, Suave a ∧ Suave b ∧ ∀ t, 0<t → Retiro (x+a*t) (cima y+b*t) := by
  obtain ⟨a,b,l,r,_,u⟩ := ley p
  obtain ⟨c,e,g,h,_,w⟩ := cima_afin y
  refine ⟨b*(c*6),e*(a*6),r.prod (g.prod (seis 1)),h.prod (l.prod (seis 1)),?_⟩
  intro t q
  have m := u (c*(6*t)) (Nat.mul_pos g.pos (by omega))
  have n := w (a*(6*t)) (Nat.mul_pos l.pos (by omega))
  rw [mul_left_comm c a] at n
  have k := (CodexBEntornoZona.admite6 y _ (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (dvd_mul_right 6 t) c) a)).mpr p
  rw [←v,mul_assoc,mul_assoc c,mul_assoc e,mul_assoc a,←m,←n]
  exact retirado k

theorem sin_previo (p : Admite y) : ¬Permanente (limite y) := by
  intro r
  obtain ⟨a,b,l,_,w⟩ := altura p rfl
  let C := cima y+b+1
  have g := grande r C (by unfold C;omega)
  have f : ∀ᶠ d in cerca, ¬Activo (C*(limite y+d)) (limite y+d) := by
    refine multiples l ?_
    intro t u
    obtain ⟨k,e,m,h⟩ := w t u
    rintro v
    apply h
    obtain ⟨_,_,q,_⟩ := m
    have z : t≤limite y+a*t := (Nat.le_mul_of_pos_left _ l.pos).trans (Nat.le_add_left _ _)
    have l₁ := Nat.le_mul_of_pos_right (cima y) (u.trans_le z)
    have l₂ := Nat.mul_le_mul_left b z
    exact activo v (by omega) (by unfold C;rw [add_mul,add_mul];omega)
  obtain ⟨_,s,t⟩ := (g.and f).exists
  exact t s

theorem imagen (p : Admite x) : (∃ y, Admite y ∧ limite y=x) ↔ ¬Permanente x := by
  refine ⟨?_,sobre p⟩
  rintro ⟨y,h,rfl⟩
  exact sin_previo h

end CodexBInversaLocal

#print axioms CodexBInversaLocal.anterior
#print axioms CodexBInversaLocal.sobre
#print axioms CodexBInversaLocal.altura
#print axioms CodexBInversaLocal.imagen
