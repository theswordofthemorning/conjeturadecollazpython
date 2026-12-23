import CodexBSiempreAlguien

/- Codex B · El primero por precio y su compañero físico.
   Si no se pierde el nombre de precio, el segundo sólo baja. -/
namespace CodexBPrimeroPrecio
open Salidas CodexBCabezaRecord CodexBCribaPrecio CodexBParejaPrecio
open CodexBPermanentePrecio CodexBParejaFranja CodexBEntrada
open IgualdadIdentitaria
variable {N M x y v m k : ℕ}

theorem hay (N : ℕ) : ∃ x, Acepta N x ∨ x=N+1 := ⟨_,.inr rfl⟩
def V (N : ℕ) := Nat.find (hay N)
def F (N : ℕ) := socio N (V N)
def R (N : ℕ) := (V N)^2+(V N-F N)

theorem dato (N : ℕ) : Acepta N (V N) ∨ V N=N+1 := Nat.find_spec (hay N)
theorem cota (h : Acepta N x) : V N≤x := Nat.find_min' (hay N) (.inl h)

theorem aceptado (h : 3≤N) : Acepta N (V N) := by
  obtain ⟨x,g⟩ := CodexBSiempreAlguien.siempre h
  exact (dato _).resolve_right (by have := (cota g).trans g.2.1;omega)

theorem positivo (N : ℕ) : 0<V N := by
  rcases dato N with p|p
  · exact p.1
  omega

theorem companero (N : ℕ) : 0<F N ∧ F N≤V N := cotas (positivo N)

theorem mono (l : N≤M) : V N≤V M := by
  by_cases q : V M≤N
  · have h := (dato M).resolve_right (by omega)
    exact cota (decrece h q l)
  exact (show V N≤N+1 from Nat.find_min' (hay N) (.inr rfl)).trans (by omega)

theorem baja (l : N≤M) (e : V N=V M) : F M≤F N := by
  unfold F
  rw [e]
  rcases dato N with p|p
  · rw [e] at p
    exact CodexBParejaPrecio.baja p ((dato M).resolve_right (by have := p.2.1;omega)) l
  have a : ¬Acepta N (V M) := by intro f;have := f.2.1;omega
  exact (cotas (N:=M) (positivo M)).2.trans (by rw [socio,ite_eq_right a])

theorem orden (l : N≤M) : R N≤R M ∧ (R N=R M ↔ V N=V M ∧ F N=F M) := by
  have a := companero N
  have b := companero M
  unfold R
  rcases (mono l).eq_or_lt with e|e
  · have h := baja l e
    rw [e]
    omega
  have u := Nat.pow_le_pow_left e 2
  rw [show (V N+1)^2=(V N)^2+2*V N+1 by ring] at u
  omega

def Menor (x : ℕ) := Permanente x ∧ ∀ y, Permanente y → x≤y

theorem techo (p : Permanente x) (N : ℕ) : V N≤x := by
  rcases le_total x N with l|l
  · exact cota (siempre p l)
  rcases l.eq_or_lt with rfl|g
  · exact cota (siempre p le_rfl)
  rcases dato N with h|h
  · exact h.2.1.trans l
  omega

theorem vence (w : ¬Permanente x) :
    ∃ K, ∀ N≥K, ¬Acepta N x := by
  have u := mt (perpetua (x:=x)) w
  push Not at u
  obtain ⟨K,h,g⟩ := u
  exact ⟨K,fun _ l t=>g (decrece t h l)⟩

theorem sube (h : ∀ y, 0<y → y≤x → ¬Permanente y) :
    ∃ K, ∀ N≥K, x<V N := by
  induction x with
  | zero => exact ⟨0,fun N _=>positivo N⟩
  | succ x ih =>
    obtain ⟨K,e⟩ := ih (fun z p q=>h z p (by omega))
    obtain ⟨A,u⟩ := vence (x:=x+1) (h _ (by omega) le_rfl)
    refine ⟨K+A+3,?_⟩
    intro N l
    have := e N (by omega)
    by_contra! v
    have g := aceptado (by omega : 3≤N)
    rw [show V N=x+1 by omega] at g
    exact u N (by omega) g

theorem fija (v : ℕ) : (∃ K, ∀ N≥K, V N=v) ↔ Menor v := by
  constructor
  · rintro ⟨K,f⟩
    have p : Permanente v := by
      apply perpetua
      intro N l
      have a := aceptado (by omega : 3≤N+K+3)
      rw [f _ (by omega)] at a
      exact decrece a l (by omega)
    exact ⟨p,fun y t=>(f K le_rfl) ▸ techo t K⟩
  rintro ⟨p,u⟩
  have := p.1
  obtain ⟨K,t⟩ := sube (x:=v-1) (by intro y _ h f;have := u y f;omega)
  exact ⟨K,fun N l=>by have := t N l;have := techo p N;omega⟩

theorem pareja (m v : ℕ) :
    (∃ K, ∀ N≥K, V N=v ∧ F N=m) ↔ Menor v ∧ Par m v := by
  constructor
  · rintro ⟨K,f⟩
    refine ⟨(fija v).mp ⟨K,fun N l=>(f N l).1⟩,(par_iff _ _).mpr ⟨K+3,?_⟩⟩
    intro N l
    obtain ⟨a,b⟩ := f N (by omega)
    rw [←a]
    exact ⟨aceptado (by omega),b⟩
  rintro ⟨h,r⟩
  obtain ⟨K,f⟩ := (fija v).mpr h
  obtain ⟨A,g⟩ := (par_iff _ _).mp r
  exact ⟨K+A,fun N l=>⟨f N (by omega),by rw [F,f N (by omega)];exact (g N (by omega)).2⟩⟩

end CodexBPrimeroPrecio

#print axioms CodexBPrimeroPrecio.mono
#print axioms CodexBPrimeroPrecio.orden
#print axioms CodexBPrimeroPrecio.fija
#print axioms CodexBPrimeroPrecio.pareja

