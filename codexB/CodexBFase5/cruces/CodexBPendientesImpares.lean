import CodexBTachaPadres

/- Codex B · Dos progresiones con pasos impares.
   Tras fijar D bits del parámetro, las citas en fechas libres ≤D
   son finitas o bien hay coincidencia en D para todos los miembros.
   En el segundo caso también coinciden las pendientes en D. -/
namespace CodexBPendientesImpares
open Salidas Reinicios CodexBTrazo Filter
variable {x y a b D i j r : ℕ}

def Cita (D x y : ℕ) : Prop :=
  ∃ i≤D, ∃ j≤D, iterar i x=iterar j y

def forma (d x m : ℕ) := (iterar d x,3^peso d x*m)

theorem dos (p : Odd a) (q : Odd b) (h : 2^i*a=2^j*b) : i=j ∧ a=b := by
  have t {u v A B : ℕ} (o : Odd A) (e : 2^u*A=2^v*B) : v≤u := by
    apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp
    have d : 2^v∣2^u*A := by rw [e];exact dvd_mul_right _ _
    exact ((Nat.coprime_two_left.mpr o).pow_left v).dvd_of_dvd_mul_right d
  have s := le_antisymm (t q h.symm) (t p h)
  exact ⟨s,Nat.mul_left_cancel (Nat.two_pow_pos _) (by rwa [s] at h)⟩

theorem rectas {X Y A B : ℕ} (h : ∃ᶠ n:ℕ in atTop, X+A*n=Y+B*n) :
    X=Y ∧ A=B := by
  obtain ⟨k,_,e⟩ := frequently_atTop.mp h 0
  obtain ⟨l,s,f⟩ := frequently_atTop.mp h (k+1)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le s
  rw [show k+1+n=k+(1+n) by omega,mul_add,mul_add B,←add_assoc,←add_assoc,e] at f
  have g := Nat.mul_right_cancel (by omega : 0<1+n) (Nat.add_left_cancel f)
  rw [g] at e
  exact ⟨Nat.add_right_cancel e,g⟩

theorem formula (l : i≤D) (x a t : ℕ) :
    iterar i (x+2^D*(a*t))=iterar i x+2^(D-i)*(3^peso i x*a)*t := by
  rw [show x+2^D*(a*t)=x+2^i*(2^(D-i)*(a*t)) by
    rw [←mul_assoc (2^i),←pow_add,Nat.add_sub_of_le l],(alzar _ _ _).1]
  ring

theorem estira (h : forma i x a=forma i y b) (l : i≤D) :
    forma D x a=forma D y b := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [forma,forma,Prod.mk.injEq] at h
  rw [forma,forma,sumar,sumar,Cota.sumaPeso,Cota.sumaPeso,h.1,pow_add,pow_add,
    mul_right_comm _ _ a,mul_right_comm _ _ b,h.2]

theorem repetida (p : Odd a) (q : Odd b) (l : i≤D) (s : j≤D)
    (h : ∃ᶠ n:ℕ in atTop, iterar i (x+2^D*(a*n))=iterar j (y+2^D*(b*n))) :
    i=j ∧ forma i x a=forma i y b := by
  simp only [formula l,formula s] at h
  obtain ⟨e,t⟩ := rectas h
  have u : Odd (3:ℕ) := by decide
  obtain ⟨k,m⟩ := dos (u.pow.mul p) (u.pow.mul q) t
  have g : i=j := by omega
  subst j
  exact ⟨rfl,Prod.ext e m⟩

theorem corte (p : Odd a) (q : Odd b) :
    (∃ᶠ n:ℕ in atTop, Cita D (x+2^D*(a*n)) (y+2^D*(b*n))) ↔
      forma D x a=forma D y b := by
  constructor
  · intro h
    have g : ∃ᶠ n:ℕ in atTop, ∃ i j : Fin (D+1),
        iterar i.val (x+2^D*(a*n))=iterar j.val (y+2^D*(b*n)) := by
      refine h.mono ?_
      rintro n ⟨i,l,j,s,e⟩
      exact ⟨⟨i,by omega⟩,⟨j,by omega⟩,e⟩
    obtain ⟨i,g⟩ := frequently_exists.mp g
    obtain ⟨j,h⟩ := frequently_exists.mp g
    have l : i.val≤D := by omega
    exact estira (repetida p q l (by omega : j.val≤D) h).2 l
  intro e
  rw [forma,forma,Prod.mk.injEq] at e
  refine (Eventually.of_forall fun n=>⟨D,le_rfl,D,le_rfl,?_⟩).frequently
  rw [(alzar _ _ _).1,(alzar _ y _).1,←mul_assoc (3^_),←mul_assoc (3^_),e.1,e.2]

end CodexBPendientesImpares
#print axioms CodexBPendientesImpares.dos
#print axioms CodexBPendientesImpares.rectas
#print axioms CodexBPendientesImpares.formula
#print axioms CodexBPendientesImpares.estira
#print axioms CodexBPendientesImpares.repetida
#print axioms CodexBPendientesImpares.corte
