import CodexBPrimerExceso

/- Codex B · Al subir el techo una unidad se elimina un único
   representante en las alturas 6k+2 y en ninguna otra altura. -/
namespace CodexBTechoFisico
open Salidas CodexBPrimerExceso CodexBFila
variable {b x y u v z n : ℕ}

/-- Si el nuevo entero queda en medio, ya era la salida al techo anterior. -/
theorem tramo (r : Sale (b+1) x y) :
    Sale b x y ∨ (Sale b x (b+1) ∧ Sale (b+1) (b+1) y) := by
  obtain ⟨z,a⟩ := corta r (show b≤b+1 by omega)
  have c := despues a (show b≤b+1 by omega) r
  have h := CodexBPrimerExceso.mayor a
  by_cases e : z=b+1
  · subst z
    exact Or.inr ⟨a,c⟩
  have g := unico (Sale.fuera (show b+1<z by omega)) c
  rw [g] at a
  exact Or.inl a

theorem sigue (a : Sale b x y) (h : b+1<y) : Sale (b+1) x y :=
  prolonga a (by omega) (Sale.fuera h)

/-- Un líder que pierde su sitio al cambiar la altura toma la salida
    agregada, o se une a alguien que la toma y era menor. -/
theorem rival (a : Lider b y x) (f : ¬Activo (b+1) x) (e : y≠b+1) :
    Sale (b+1) (b+1) y ∧ ∃ z, 0<z ∧ z<x ∧ Sale b z (b+1) := by
  obtain ⟨p,g,q,w⟩ := a
  have l : b+1<y := by have := CodexBPrimerExceso.mayor q;omega
  have u : ∃ z, 0<z ∧ z<x ∧ Sale (b+1) z y := by
    by_contra! t
    exact f ⟨y,p,by omega,sigue q l,t⟩
  obtain ⟨z,h,k,r⟩ := u
  rcases tramo r with m|⟨s,d⟩
  · exact False.elim (w _ h k m)
  exact ⟨d,z,h,k,s⟩

theorem en_medio (a : Lider b (b+1) x) (f : ¬Activo (b+1) x)
    (l : Sale (b+1) (b+1) y) : ∃ z, 0<z ∧ z<x ∧ Sale b z y := by
  obtain ⟨p,g,q,w⟩ := a
  have u : ∃ z, 0<z ∧ z<x ∧ Sale (b+1) z y := by
    by_contra! t
    exact f ⟨y,p,by omega,prolonga q (by omega) l,t⟩
  obtain ⟨z,h,k,r⟩ := u
  rcases tramo r with m|⟨s,_⟩
  · exact ⟨z,h,k,m⟩
  exact False.elim (w _ h k s)

theorem separados (a : Lider b (b+1) x) (f : ¬Activo (b+1) x)
    (k : Lider b v u) (g : ¬Activo (b+1) u) (e : v≠b+1) : False := by
  obtain ⟨q,z,p,t,h⟩ := rival k g e
  obtain ⟨y,w,l,r⟩ := en_medio a f q
  by_cases d : z<x
  · exact a.2.2.2 z p d h
  exact k.2.2.2 y w (by omega) r

theorem unico_por_altura (a : SaleDeLista b x) (c : SaleDeLista b u) : x=u := by
  obtain ⟨⟨y,r⟩,f⟩ := a
  obtain ⟨⟨v,k⟩,g⟩ := c
  by_cases h : y=b+1
  · subst y
    by_cases l : v=b+1
    · subst v
      exact dos_lideres r k
    exact False.elim (separados r f k g l)
  by_cases l : v=b+1
  · subst v
    exact False.elim (separados k g r f h)
  have e := unico (rival r f h).1 (rival k g l).1
  subst v
  exact dos_lideres r k

theorem nadie_salta_mas (h : (b+1)%2=1) (r : Sale b x (T (b+1))) (l : x≤b) : False := by
  obtain ⟨z,k,p⟩ := anterior r l
  unfold T at p
  split_ifs at p <;> omega

theorem altura (a : SaleDeLista b x) : (b+1)%6=2 := by
  obtain ⟨⟨y,r⟩,f⟩ := a
  have u : ∃ z, z≤b ∧ T z=b+1 := by
    by_cases e : y=b+1
    · subst y
      exact anterior r.2.2.1 r.2.1
    obtain ⟨_,z,_,k,s⟩ := rival r f e
    exact anterior s (k.le.trans r.2.1)
  obtain ⟨z,g,k⟩ := u
  have p : (b+1)%3=2 := by unfold T at k;split at k <;> omega
  by_contra h
  have i : (b+1)%2=1 := by omega
  have q : Sale (b+1) (b+1) (T (b+1)) :=
    Sale.dentro le_rfl (Sale.fuera (by unfold T;split <;> omega))
  by_cases e : y=b+1
  · subst y
    obtain ⟨_,_,l,s⟩ := en_medio r f q
    exact nadie_salta_mas i s (l.le.trans r.2.1)
  have j := unico (rival r f e).1 q
  subst y
  exact nadie_salta_mas i r.2.2.1 r.2.1

theorem retorno (q : Sale (b+1) (b+1) y) : Sale b (T (b+1)) y := by
  cases q with
  | fuera h => omega
  | dentro _ r =>
    rcases tramo r with s|⟨s,_⟩
    · exact s
    obtain ⟨i,e,f⟩ := hasta s
    obtain ⟨j,u,l⟩ := hasta r
    have gl : b+1<y := CodexBPrimerExceso.mayor r
    have ij : i≤j := by
      by_contra! h
      have z := f _ h
      rw [u] at z
      omega
    have aux (a : ℕ) (g : iterar a (T (b+1))=y) : i<a := by
      by_contra! k
      rcases lt_or_eq_of_le k with m|m
      · have := f _ m
        omega
      subst a
      omega
    clear l ij
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have z := aux _ u
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le z
      have w : iterar k (T (b+1))=y := by
        rw [hk,show i+1+k=i+(k+1) by omega,sumar,e,iterar] at u
        exact u
      exact ih k (by omega) w

theorem existe (h : (b+1)%6=2) :
    ∃ x, SaleDeLista b x ∧ 3*x+1≤2*(b+1) := by
  let z := (2*(b+1)-1)/3
  have p : 0<z := by unfold z;omega
  have l : z≤b := by unfold z;omega
  have e : T z=b+1 := by unfold z T;split <;> omega
  obtain ⟨x,a,u⟩ := lider p l (Sale.dentro l (by rw [e];exact Sale.fuera (by omega) : Sale b (T z) (b+1)))
  by_cases k : Activo (b+1) x
  · obtain ⟨y,_,_,r,w⟩ := k
    have q := despues a.2.2.1 (show b≤b+1 by omega) r
    have g := retorno q
    have j : T (b+1)=(b+1)/2 := by unfold T;split <;> omega
    rw [j] at g
    obtain ⟨v,d,t⟩ := lider (by omega : 0<(b+1)/2) (by omega) g
    have b' := CodexBPrimerExceso.mayor r
    have m := sigue d.2.2.1 b'
    have xv : x<v := by
      rcases lt_trichotomy x v with c|c|c
      · exact c
      · subst v
        have := unico a.2.2.1 d.2.2.1
        omega
      exact False.elim (w _ d.1 c m)
    refine ⟨v,⟨⟨_,d⟩,?_⟩,by omega⟩
    rintro ⟨t',s⟩
    have y' := unico m s.2.2.1
    subst t'
    exact s.2.2.2 x a.1 xv r
  exact ⟨x,⟨⟨_,a⟩,k⟩,by unfold z at u;omega⟩

theorem paso (b : ℕ) : (∃ x, SaleDeLista b x) ↔ (b+1)%6=2 := by
  exact ⟨fun ⟨_,r⟩=>altura r,fun h=>by obtain ⟨x,w,_⟩:=existe h;exact ⟨x,w⟩⟩

end CodexBTechoFisico

#print axioms CodexBTechoFisico.unico_por_altura
#print axioms CodexBTechoFisico.altura
#print axioms CodexBTechoFisico.existe
#print axioms CodexBTechoFisico.paso
