import CodexBPrecioOrbita

/- Codex B · Un criterio puntual de permanencia por precio.
   Activo se refiere al orden físico, con los dos caminos bajo el techo.
   El centro queda excluido de las progresiones del criterio. -/
namespace CodexBPermanentePrecio
open Filter Salidas Reinicios CodexBEntorno CodexBPrecioTecho CodexBPrimeraAcotada
open CodexBPrimerExceso CodexBPotencialCaja CodexBEntrada CodexBFila
variable {x y b C i j z : ℕ}

def Permanente (x : ℕ) := 0<x ∧ ∀ j, ¬Pierde x j
def Crece (x : ℕ) :=
  ∀ C : ℕ, 0<C → ∀ᶠ d in cerca, Activo (C*(x+d)) (x+d)

theorem escapa (w : Permanente x) : Function.Injective (fun j=>iterar j x) := by
  apply fuga.mp
  intro h
  obtain ⟨j,g⟩ := CodexBPrecioOrbita.pierde w.1 h
  exact w.2 j g

theorem inactivo (v : Cita x j b) : ¬Activo b x := by
  obtain ⟨a,y,i,p,l,e,t⟩ := v
  rintro ⟨z,_,_,h,w⟩
  have r := CodexBPermanencia.tras (i:=j) (fun k u=>a k u.le) h
  rw [←e] at r
  exact w y p l (desde (i:=i) (fun k u=>t k u.le) r)

theorem activo_antes (p : 0<x) (l : x≤b) (f : b<iterar j x)
    (h : ∀ i<j, ¬Visita x i b) : Activo b x := by
  obtain ⟨z,w⟩ := cruza f
  refine ⟨z,p,l,w,?_⟩
  intro y q m r
  obtain ⟨i,e,t⟩ := CodexBEnlaceFG.punto l w
  obtain ⟨k,g,u⟩ := CodexBEnlaceFG.punto (m.le.trans l) r
  have a : i<j := by
    by_contra! o
    exact f.not_ge (t _ o)
  refine h i a ⟨y,k,q,m,?_,u⟩
  have s := CodexBPrimerExceso.mayor w
  have v := t i le_rfl
  have v' := u k le_rfl
  unfold T at e g
  split_ifs at e g <;> omega

theorem superacion (u : 2^j*C<3^peso j x) :
    ∀ᶠ d in cerca, C*(x+d)<iterar j (x+d) := by
  refine ((dos j).divide.and ((cociente (dos j)).eventually (alto (C*x)))).mono ?_
  rintro d ⟨w,h⟩
  let t := d/2^j
  have r : d=2^j*t := (Nat.mul_div_cancel' w).symm
  have m := Nat.mul_le_mul_right t u
  rw [Nat.succ_mul] at m
  rw [r,(alzar _ _ _).1]
  change C*x<t at h
  linarith only [m,h,Nat.zero_le (iterar j x)]

theorem grande (p : Permanente x) : Crece x := by
  intro C l
  obtain ⟨k,v⟩ := CodexBPrecioOrbita.sube p.1 (escapa p) C
  refine ((superacion (v k le_rfl)).and (sin_visita p.1 (p.2 k) C)).mono ?_
  rintro d ⟨e,h⟩
  exact activo_antes (by have := p.1;omega) (Nat.le_mul_of_pos_left _ l) e
    (fun i w=>h i w.le)

theorem acotado (p : 0<x) (n : ¬Permanente x) :
    ∃ A, 0<A ∧ ∀ C, A≤C → ∀ᶠ d in cerca, ¬Activo (C*(x+d)) (x+d) := by
  have l : ∃ j, Pierde x j := by
    by_contra! g
    exact n ⟨p,g⟩
  obtain ⟨_,h⟩ := l
  obtain ⟨A,k,s⟩ := suficiente h
  exact ⟨A,k,fun C t=>(s C t).mono (fun _ e=>inactivo e)⟩

theorem equivalencia (p : 0<x) : Crece x ↔ Permanente x := by
  refine ⟨fun w=>?_,grande⟩
  by_contra h
  obtain ⟨A,q,r⟩ := acotado p h
  obtain ⟨_,a,b⟩ := ((w A q).and (r A le_rfl)).exists
  exact b a

theorem frecuente (p : 0<x) : Permanente x ↔
    ∀ C : ℕ, 0<C → ∃ᶠ d in cerca, Activo (C*(x+d)) (x+d) := by
  refine ⟨fun w C u=>(grande w C u).frequently,fun t=>?_⟩
  by_contra h
  obtain ⟨A,q,r⟩ := acotado p h
  exact t A q (r A le_rfl)

theorem admite (g : Permanente x) : Admite x := by
  have p := g.1
  constructor
  · by_contra! a
    apply g.2 1
    exact ⟨T x,0,by unfold T;split <;> omega,rfl,.inl (by
      simp [peso,show x%2=0 by omega])⟩
  · intro h
    let y := (2*x-1)/3
    have f : T y=x := by unfold T y;split <;> omega
    exact g.2 0 ⟨y,1,by unfold y;omega,f,.inl (by
      simp [peso,show y%2=1 by unfold y;omega])⟩

end CodexBPermanentePrecio

#print axioms CodexBPermanentePrecio.escapa
#print axioms CodexBPermanentePrecio.grande
#print axioms CodexBPermanentePrecio.acotado
#print axioms CodexBPermanentePrecio.equivalencia
#print axioms CodexBPermanentePrecio.frecuente
#print axioms CodexBPermanentePrecio.admite
