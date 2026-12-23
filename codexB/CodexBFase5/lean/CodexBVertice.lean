import CodexBVisita

/- Codex B · Qué primeros encuentros con un menor corresponden
   a una V. El socio puede haber llegado en cualquier fecha. -/
namespace CodexBVertice
open Salidas CodexBIdentidad CodexBVisita
variable {u v t x y d : ℕ}

def EsV (v : ℕ) : Prop := v%6=4
def impar (v : ℕ) := (v-1)/3
noncomputable def alto (v : ℕ) := max (owner (impar v)) (owner v)
noncomputable def bajo (v : ℕ) := min (owner (impar v)) (owner v)

def Asigna (v x : ℕ) : Prop :=
  x%2=1 ∧ ∃ d, Primera x (d+1) ∧
    ((iterar (d+1) x%3=2 ∧ v=2*iterar (d+1) x) ∨
     (iterar (d+1) x%3=1 ∧ v=4*iterar (d+1) x))

theorem unica (a : Asigna v x) (b : Asigna u x) : v=u := by
  obtain ⟨_,i,h,p⟩ := a
  obtain ⟨_,j,g,q⟩ := b
  have e := Nat.succ.inj (CodexBVisita.unica h g)
  subst j
  omega

theorem asigna (p : x%2=1) (e : Primera x (d+1)) : ∃ v, Asigna v x := by
  have r := trito p d
  by_cases h : iterar (d+1) x%3=2
  · exact ⟨_,p,d,e,Or.inl ⟨h,rfl⟩⟩
  exact ⟨_,p,d,e,Or.inr ⟨by omega,rfl⟩⟩

theorem esV (a : Asigna v x) : EsV v := by
  obtain ⟨_,_,_,h⟩ := a
  unfold EsV
  omega

theorem brazos (h : EsV v) :
    impar v%2=1 ∧ v=3*impar v+1 ∧ T (impar v)=v/2 ∧ T v=v/2 ∧
    v/2%3=2 ∧ 0<impar v ∧ impar v<v/2 := by
  unfold EsV at h
  unfold impar T
  split_ifs <;> omega

theorem ultimo (z : ℕ) : owner z=z ∨
    ∃ y, T y=z ∧ owner y=owner z := by
  obtain ⟨d,e⟩ := reaches z
  cases d with
  | zero => exact Or.inl e
  | succ i =>
    rw [CodexBVisita.paso] at e
    refine Or.inr ⟨_,e,le_antisymm (tramite _ _) ?_⟩
    simpa only [e] using luego (iterar i (owner z))

theorem impar_menor (z : ℕ) (h : owner z<z) : owner z%2=1 := by
  obtain ⟨d,e⟩ := reaches z
  cases d with
  | zero => change owner z=z at e;omega
  | succ d =>
    rw [iterar] at e
    have a := least (v:=z) ⟨d,e⟩
    have b := positive (show 0<z by omega)
    unfold T at a
    split at a <;> omega

theorem dos (h : EsV v) (e : T y=v/2) : y=impar v ∨ y=v := by
  unfold T at e
  unfold impar
  unfold EsV at h
  split at e <;> omega

theorem minimo (h : EsV v) : owner (v/2)=bajo v := by
  obtain ⟨_,_,p,q,_,_,s⟩ := brazos h
  have a := luego (impar v)
  have b := luego v
  rw [p] at a
  rw [q] at b
  have j := propio (impar v)
  unfold bajo
  rcases ultimo (v/2) with f|⟨y,g,r⟩
  · omega
  have := dos h g
  rcases this with rfl|rfl <;> omega

theorem unico_brazo (ht : t%3=1) (g : T y=t) : y=2*t := by
  unfold T at g
  split at g <;> omega

theorem directo (ht : t%3=1) : owner t=min t (owner (2*t)) := by
  have a := luego (2*t)
  rw [show T (2*t)=t by unfold T;split <;> omega] at a
  have b := propio t
  rcases ultimo t with f|⟨y,g,r⟩
  · omega
  rw [unico_brazo ht g] at r
  omega

theorem alto_iff (h : EsV v) (px : x%2=1) :
    (∃ d, Primera x (d+1) ∧ v=2*iterar (d+1) x) ↔
     x=alto v ∧ bajo v<alto v := by
  have hx : 0<x := by omega
  obtain ⟨_,_,p,q,_,f,j⟩ := brazos h
  have a := minimo h
  constructor
  · rintro ⟨d,r,s⟩
    rw [CodexBVisita.paso] at s
    have g : T (iterar d x)=v/2 := by omega
    obtain ⟨b,c⟩ := (exacta hx).mp r
    rw [g,a] at c
    unfold alto bajo at *
    rcases dos h g with w|w <;> rw [w] at b <;> omega
  · rintro ⟨r,s⟩
    have ay : ∃ y, 0<y ∧ T y=v/2 ∧ owner y=x := by
      unfold alto at r
      by_cases g : owner (impar v)≤owner v
      · exact ⟨v,by omega,q,by omega⟩
      exact ⟨impar v,f,p,by omega⟩
    obtain ⟨y,b,c,k⟩ := ay
    obtain ⟨d,i,l⟩ := arista b (by rw [c,a,k,r];exact s)
    rw [k] at i l
    exact ⟨d,l,by rw [CodexBVisita.paso,i,c];unfold EsV at h;omega⟩

theorem bajo_iff (h : EsV v) (px : x%2=1) :
    (∃ d, Primera x (d+1) ∧ v=4*iterar (d+1) x) ↔
     x=bajo v ∧ v%4=0 ∧ v<4*bajo v := by
  have hx : 0<x := by omega
  have v6 : v%6=4 := h
  have a := minimo h
  constructor
  · rintro ⟨d,r,s⟩
    rw [CodexBVisita.paso] at s
    have k : T (iterar d x)%3=1 := by omega
    have u := unico_brazo k (rfl : T (iterar d x)=_)
    obtain ⟨b,c⟩ := (exacta hx).mp r
    rw [directo k,←u] at c
    rw [show v/2=iterar d x by omega,b] at a
    omega
  · rintro ⟨r,s,w⟩
    have g : T (v/2)=v/4 := by unfold T;split <;> omega
    have m : owner (T (v/2))<owner (v/2) := by
      rw [g,a]
      exact lt_of_le_of_lt (propio _) (by omega)
    obtain ⟨d,b,c⟩ := arista (show 0<v/2 by omega) m
    rw [a,←r] at b c
    exact ⟨d,c,by rw [CodexBVisita.paso,b,g];omega⟩

theorem cuenta (h : EsV v) : Asigna v x ↔
    (x=alto v ∧ bajo v<alto v ∧ alto v%2=1) ∨
    (x=bajo v ∧ v%4=0 ∧ v<4*bajo v) := by
  have w : v%6=4 := h
  constructor
  · rintro ⟨p,d,r,⟨_,s⟩|⟨_,s⟩⟩
    · obtain ⟨a,b⟩ := (alto_iff h p).mp ⟨d,r,s⟩
      exact Or.inl ⟨a,b,a ▸ p⟩
    exact Or.inr ((bajo_iff h p).mp ⟨d,r,s⟩)
  · rintro (⟨e,f,g⟩|⟨e,f,g⟩)
    · have p : x%2=1 := by omega
      obtain ⟨d,a,b⟩ := (alto_iff h p).mpr ⟨e,f⟩
      exact ⟨p,d,a,Or.inl ⟨by omega,b⟩⟩
    · have p : x%2=1 := by
        obtain ⟨_,_,_,_,_,_,j⟩ := brazos h
        have l := propio (impar v)
        rw [e,←minimo h]
        apply impar_menor
        rw [minimo h]
        unfold bajo
        omega
      obtain ⟨d,a,b⟩ := (bajo_iff h p).mpr ⟨e,f,g⟩
      exact ⟨p,d,a,Or.inr ⟨by omega,b⟩⟩

theorem a_lo_sumo_dos {z : ℕ} (a : Asigna v x) (b : Asigna v y) (c : Asigna v z) :
    x=y ∨ x=z ∨ y=z := by
  have h := esV a
  rw [cuenta h] at a b c
  omega

theorem limite (a : Asigna v x) : x<v := by
  have h := esV a
  obtain ⟨_,_,_,_,_,_,j⟩ := brazos h
  have b := propio (impar v)
  have c := propio v
  have k : v%6=4 := h
  rw [cuenta h] at a
  unfold alto bajo at a
  omega

end CodexBVertice

#print axioms CodexBVertice.asigna
#print axioms CodexBVertice.unica
#print axioms CodexBVertice.minimo
#print axioms CodexBVertice.directo
#print axioms CodexBVertice.cuenta
#print axioms CodexBVertice.a_lo_sumo_dos
#print axioms CodexBVertice.limite
