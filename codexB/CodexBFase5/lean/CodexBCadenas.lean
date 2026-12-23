import CodexBRecorrido

/- Codex B · A cada salida abierta le corresponde un camino finito de L.
   Comienza en el nombre que conserva la salida y termina en la primera
   cima que todavía no ha entrado. -/
namespace CodexBCadenas
open Salidas IgualdadIdentitaria CodexBFila CodexBPrimerExceso CodexBTechoFisico
open CodexBPermanencia CodexBCima CodexBRecorrido
variable {x y z s b c n i : ℕ}

theorem final_impar (r : Sale b x y) (g : Sube x z) (h : b<z) : Sube y z := by
  induction r with
  | fuera => exact g
  | dentro u _ ih =>
    cases g with
    | aqui => omega
    | mas _ k => exact ih k

theorem final_par (r : Sale b x y) (h : b<cima x) (p : y%2=0) :
    cima x=y := by
  have s := final_impar r (correcta x).1 h
  exact fin_unico s (.aqui _) (correcta x).2 p

theorem cadena (a : Activo b x) : ∃ y, Tramo b x y ∧ b<cima y ∧ y≤b := by
  induction b generalizing x with
  | zero =>
    obtain ⟨_,p,l,_⟩ := a
    omega
  | succ b ih =>
    have p := admisible a
    have l : x≤b+1 := by obtain ⟨_,_,k,_⟩:=a;exact k
    by_cases q : x=b+1
    · exact ⟨x,tramo_cero _ _,q ▸ (es_cima p.1).1,l⟩
    obtain ⟨y,t,u,r⟩ := ih (activo a (by omega) (by omega))
    by_cases f : b+1<cima y
    · exact ⟨y,alarga t (by omega),f,by omega⟩
    have e : cima y=b+1 := by omega
    have py : Admite y := by obtain ⟨j,rfl,_⟩:=t;exact (pasos p _).1
    have m := (unidos_tramo p t).mpr (mismo_techo py e).1
    obtain ⟨g,k⟩ := retiro py e
    obtain ⟨z,v,d,w⟩ := ih g
    obtain ⟨s,h⟩ := g
    have ne : s≠b+1 := by
      intro j
      subst s
      obtain ⟨i,c⟩ := activo a (show x≤b by omega) (by omega)
      have h' := unico c.2.2.1 m
      subst i
      exact k ((dos_lideres c h) ▸ a)
    have hz : b+1<cima z := by
      by_contra! cut
      have pz : Admite z := by obtain ⟨j,rfl,_⟩:=v;exact (pasos (adm py) _).1
      have u' := (mismo_techo pz (by omega : cima z=b+1)).1
      exact ne (unico h.2.2.1 ((unidos_tramo (adm py) v).mpr u'))
    exact ⟨z,concatena t e v,hz,by omega⟩

theorem exacta (a : Lider b s x) : ∃ y, Tramo b x y ∧ b<cima y ∧
    y≤b ∧ Sale b y s ∧ cima s=cima y := by
  obtain ⟨y,t,q,l⟩ := cadena ⟨_,a⟩
  have r := (unidos_tramo (admisible ⟨_,a⟩) t).mp a.2.2.1
  exact ⟨y,t,q,l,r,fin_unico (correcta s).1 (final_impar r (correcta y).1 q)
    (correcta s).2 (correcta y).2⟩

theorem lider_hasta (a : Lider b (b+1) x) (p : Admite y) (e : cima y=b+1) :
    Tramo b x y := by
  obtain ⟨z,t,h,_,r,_⟩ := exacta a
  have pz : Admite z := by
    obtain ⟨j,rfl,_⟩ := t
    exact (pasos (admisible ⟨_,a⟩) j).1
  have u : (b+1)%2=0 := e ▸ (correcta y).2
  have eq := final_par r h u
  have f : fila z=fila y := by unfold fila;rw [eq,e]
  rwa [←CodexBCima.inyectiva pz p f]

theorem menor_cadena (a : Lider b s x) (t : Tramo b x y) : x≤y := by
  have p := admisible ⟨_,a⟩
  have r := (unidos_tramo p t).mp a.2.2.1
  have j : Admite y := by obtain ⟨i,rfl,_⟩:=t;exact (pasos p i).1
  exact le_of_not_gt (fun l=>a.2.2.2 y (by unfold Admite at j;omega) l r)

/-- Si se retira el líder del lado de la cima, se cierra una vuelta.
    En caso contrario la cadena empieza más abajo. -/
theorem dos_casos (p : Admite y) (e : cima y=b+1) :
    (Lider b (b+1) (L y) ∧ Tramo b (L y) y) ∨
    (∃ x, Lider b (b+1) x ∧ x<L y ∧ Tramo b x y) := by
  obtain ⟨⟨s,g⟩,u⟩ := retiro p e
  by_cases q : s=b+1
  · subst s
    exact Or.inl ⟨g,lider_hasta g p e⟩
  obtain ⟨_,z,t,l,r⟩ := rival g u q
  obtain ⟨x,a,d⟩ := lider t (l.le.trans g.2.1) r
  exact Or.inr ⟨x,a,d.trans_lt l,lider_hasta a p e⟩

end CodexBCadenas

#print axioms CodexBCadenas.cadena
#print axioms CodexBCadenas.exacta
#print axioms CodexBCadenas.lider_hasta
#print axioms CodexBCadenas.menor_cadena
#print axioms CodexBCadenas.dos_casos
