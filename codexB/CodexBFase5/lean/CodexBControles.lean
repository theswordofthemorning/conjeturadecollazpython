import CodexBGrado

/- Codex B · Encuentros puntuales con el reloj del socio totalmente libre.
   El límite solo afecta al coste de la comprobación de las exclusiones. -/
namespace CodexBControles
open Salidas CodexBIdentidad CodexBVisita CodexBVertice CodexBFila
variable {x y z k d j : ℕ}

def evita (y : ℕ) : ℕ → ℕ → Bool
  | 0, z => decide (z≤2)
  | k+1, z => if z≤2 then true else decide (z≠y) && evita y k (T z)

theorem pequeño (p : z≤2) (d : ℕ) : iterar d z≤2 := by
  induction d generalizing z with
  | zero => exact p
  | succ d ih => exact ih (by unfold T;split <;> omega)

theorem evita_mal (g : 2<y) (h : evita y k z=true) (d : ℕ) : iterar d z≠y := by
  induction k generalizing z d with
  | zero =>
    have a : z≤2 := of_decide_eq_true h
    have := pequeño a d
    omega
  | succ k ih =>
    by_cases b : z≤2
    · have := pequeño b d
      omega
    rw [evita,ite_eq_right b,Bool.and_eq_true] at h
    cases d with
    | zero => exact of_decide_eq_true h.1
    | succ d => exact ih h.2 _

def control (x j k : ℕ) : Bool :=
  (List.range x).all (evita (iterar j x) k)

theorem certifica (hx : 0<x) (a : 2<iterar j x) (r : control x j k=true)
    (_p : 0<z) (q : z<x) (e : iterar d z=iterar (j+1) x) :
    Primera x (j+1) := by
  apply (exacta hx).mpr
  refine ⟨le_antisymm (tramite _ _) ?_,?_⟩
  · by_contra! h
    obtain ⟨i,f⟩ := reaches (iterar j x)
    unfold control at r
    exact evita_mal a (List.all_eq_true.mp r _ (List.mem_range.mpr h)) i f
  · rw [←CodexBVisita.paso]
    exact lt_of_le_of_lt (least ⟨d,e⟩) q

set_option maxHeartbeats 1800000

theorem primer25 : Primera 25 2 :=
  certifica (z:=19) (d:=0) (k:=100) (j:=1) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide)

theorem primer39 : Primera 39 8 :=
  certifica (z:=25) (d:=1) (k:=100) (j:=7) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide)

theorem doble : Asigna 76 25 ∧ Asigna 76 39 :=
  ⟨⟨rfl,1,primer25,Or.inr ⟨rfl,rfl⟩⟩,⟨rfl,7,primer39,Or.inl ⟨rfl,rfl⟩⟩⟩

theorem dos_filas : mayor 76=39 ∧ mayor 19=25 := by
  exact ⟨((baja (x:=39) (n:=76) rfl).mpr
    ⟨⟨rfl,by decide⟩,8,primer39,rfl⟩).2.symm,
    ((baja (x:=25) (n:=19) rfl).mpr ⟨⟨rfl,by decide⟩,2,primer25,rfl⟩).2.symm⟩

theorem primer27 : Primera 27 59 :=
  certifica (z:=15) (d:=1) (k:=100) (j:=58) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem testigo27 :
    Asigna 46 27 ∧ mayor 46=27 ∧ iterar 63 27=40 ∧ (CodexBGrado.filas 27 59).card=53 := by
  refine ⟨⟨rfl,58,primer27,Or.inl ⟨by decide +kernel,by decide +kernel⟩⟩,?_,
    by decide +kernel,?_⟩
  · exact ((baja (x:=27) (n:=46) rfl).mpr
      ⟨⟨rfl,by decide⟩,59,primer27,by unfold clave;decide +kernel⟩).2.symm
  rw [CodexBGrado.exacto (by decide) primer27,CodexBGrado.suma]
  decide +kernel

theorem primer159 : Primera 159 7 :=
  certifica (z:=111) (d:=16) (k:=180) (j:=6) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

theorem primer327 : Primera 327 21 :=
  certifica (z:=250) (d:=0) (k:=180) (j:=20) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

theorem sitios :
    Asigna 1822 159 ∧ Asigna 1000 327 ∧ mayor 1822=159 ∧ mayor 250=327 :=
  ⟨⟨rfl,6,primer159,Or.inl ⟨rfl,rfl⟩⟩,⟨rfl,20,primer327,Or.inr ⟨rfl,rfl⟩⟩,
    ((baja (x:=159) (n:=1822) rfl).mpr ⟨⟨rfl,by decide⟩,7,primer159,rfl⟩).2.symm,
    ((baja (x:=327) (n:=250) rfl).mpr ⟨⟨rfl,by decide⟩,21,primer327,rfl⟩).2.symm⟩

end CodexBControles

#print axioms CodexBControles.certifica
#print axioms CodexBControles.doble
#print axioms CodexBControles.dos_filas
#print axioms CodexBControles.testigo27
#print axioms CodexBControles.sitios
