import CodexBPeriodoLocal

/- Codex B · Una flecha afín tiene dos pasos con factores dos y tres.
   Los relojes de la cita son comunes a toda la progresión.
   La fórmula para F se exige sólo con parámetro positivo. -/
namespace CodexBFlechaAfin
open Filter Salidas Reinicios CodexBEntorno CodexBFila CodexBEntrada
open IgualdadIdentitaria CodexBIdentidad
variable {x y z a b c e : ℕ} {F G : ℕ → ℕ}

def Enlaza (x y a b : ℕ) : Prop :=
  ∃ i j, ∀ t, iterar i (x+a*t)=iterar j (y+b*t)

def Afin (F : ℕ → ℕ) (x y : ℕ) : Prop :=
  ∃ a b, Suave a ∧ Suave b ∧ Enlaza x y a b ∧ ∀ t, 0<t → F (x+a*t)=y+b*t

theorem Enlaza.centro (h : Enlaza x y a b) : Identicos x y := by
  obtain ⟨i,j,t⟩ := h
  exact (shortcut _ _).mpr ⟨i,j,by simpa using t 0⟩

theorem Enlaza.inv (h : Enlaza x y a b) : Enlaza y x b a := by
  obtain ⟨i,j,t⟩ := h
  exact ⟨j,i,fun r=>(t r).symm⟩

theorem Enlaza.trans (h : Enlaza x y a b) (g : Enlaza y z c e) :
    Enlaza x z (a*c) (e*b) := by
  obtain ⟨i,j,t⟩ := h
  obtain ⟨k,l,s⟩ := g
  refine ⟨i+k,l+j,?_⟩
  intro r
  rw [mul_assoc,mul_assoc,sumar,t,sumar,←s,←sumar,←sumar,add_comm j k,mul_left_comm b c]

theorem Enlaza.iguales (h : Enlaza x x a b) (u : ¬Repite x) : a=b := by
  obtain ⟨i,j,t⟩ := h
  have r : i=j := fuga.mp u (by simpa using t 0)
  subst j
  have e := t (2^i)
  rw [mul_comm a,mul_comm b,(alzar _ _ _).1,(alzar _ _ _).1] at e
  exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel e)

theorem Afin.centro (h : Afin F x y) : Identicos x y := by
  obtain ⟨_,_,_,_,u,_⟩ := h
  exact u.centro

theorem Afin.id (x : ℕ) : Afin (fun s=>s) x x :=
  ⟨1,1,uno,uno,⟨0,0,fun _=>rfl⟩,fun _ _=>rfl⟩

theorem Afin.comp (h : Afin F x y) (g : Afin G y z) : Afin (fun s=>G (F s)) x z := by
  obtain ⟨a,b,l,r,m,t⟩ := h
  obtain ⟨c,e,u,v,n,s⟩ := g
  refine ⟨a*c,e*b,l.prod u,v.prod r,m.trans n,?_⟩
  intro k p
  dsimp only
  rw [mul_assoc,t _ (Nat.mul_pos u.pos p),mul_left_comm b c,s _ (Nat.mul_pos r.pos p),
    mul_assoc]

theorem Afin.unico (h : Afin F x y) (g : Afin F x z) : y=z := by
  obtain ⟨a,b,l,_,_,t⟩ := h
  obtain ⟨c,e,u,_,_,s⟩ := g
  have w (k : ℕ) (p : 0<k) : y+b*c*k=z+e*a*k := by
    rw [mul_assoc,mul_assoc,←t _ (Nat.mul_pos u.pos p),←s _ (Nat.mul_pos l.pos p),
      mul_left_comm a c]
  have := w 1 (by decide)
  have := w 2 (by decide)
  omega

theorem Afin.inyectiva (h : Afin F x y) (g : Afin F z y)
    (inj : Function.Injective F) : x=z := by
  obtain ⟨a,b,_,r,_,t⟩ := h
  obtain ⟨c,e,_,v,_,s⟩ := g
  have w (k : ℕ) (p : 0<k) : x+a*e*k=z+c*b*k := by
    apply inj
    rw [mul_assoc,mul_assoc,t _ (Nat.mul_pos v.pos p),s _ (Nat.mul_pos r.pos p),
      mul_left_comm b e]
  have := w 1 (by decide)
  have := w 2 (by decide)
  omega

theorem multiples (s : Suave a) {P : ℕ → Prop} (h : ∀ k, 0<k → P (a*k)) :
    ∀ᶠ d in cerca, P d := by
  refine (s.divide.and (alto 0)).mono ?_
  rintro _ ⟨⟨k,rfl⟩,w⟩
  exact h k (Nat.pos_of_mul_pos_left w)

theorem Afin.vecindad (h : Afin F x y) {P : ℕ → Prop}
    (t : ∀ᶠ d in cerca, P (y+d)) : ∀ᶠ d in cerca, P (F (x+d)) := by
  obtain ⟨a,b,l,r,_,u⟩ := h
  obtain ⟨k,g⟩ := entorno.mp t
  refine multiples (l.prod (seis k)) ?_
  intro n w
  rw [mul_assoc,u _ (by positivity)]
  exact g _ (Nat.mul_pos r.pos (by positivity)) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

theorem Afin.vuelve (h : Afin F x x) (u : ¬Repite x) :
    ∀ᶠ d in cerca, F (x+d)=x+d := by
  obtain ⟨_,_,l,_,m,g⟩ := h
  rw [←m.iguales u] at g
  exact multiples l g

theorem Afin.a_menudo (h : Afin F x y) (r : ∃ᶠ d in cerca, F (x+d)=x+d) :
    y=x := by
  obtain ⟨a,b,l,_,_,g⟩ := h
  have w (N : ℕ) : ∃ t, N<t ∧ y+b*t=x+a*t := by
    obtain ⟨d,e,u,v⟩ := (r.and_eventually (l.divide.and
      ((cociente l).eventually (alto N)))).exists
    refine ⟨d/a,v,?_⟩
    rw [←g _ (by omega),Nat.mul_div_cancel' u,e]
  obtain ⟨t,_,f⟩ := w 0
  obtain ⟨s,m,k⟩ := w t
  have q : (s-t)*a=(s-t)*b := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le m.le
    rw [Nat.add_sub_cancel_left,mul_comm j,mul_comm j b]
    rw [mul_add,mul_add] at k
    omega
  have v := Nat.eq_of_mul_eq_mul_left (by omega : 0<s-t) q
  rw [v] at f
  omega

end CodexBFlechaAfin

#print axioms CodexBFlechaAfin.Enlaza.iguales
#print axioms CodexBFlechaAfin.Afin.comp
#print axioms CodexBFlechaAfin.Afin.unico
#print axioms CodexBFlechaAfin.Afin.inyectiva
#print axioms CodexBFlechaAfin.Afin.vuelve
#print axioms CodexBFlechaAfin.Afin.a_menudo
