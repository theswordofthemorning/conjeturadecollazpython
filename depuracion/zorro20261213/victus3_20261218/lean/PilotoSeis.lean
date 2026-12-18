import DesplazaSeis

/-! Descuento por clases ya cubiertas y descarte por precio.
El control se hace con 81 restos y hasta 16 desplazamientos por resto. -/
namespace PilotoSeis
open Salidas Reinicios FechaImpar CuatroImpares CuentaPares IdentidadBase
set_option maxHeartbeats 25000000

variable {t h m j k : Nat}

def Vieja (t : Nat) := t%9=4 ∨ t%81=3 ∨ t%81=52

theorem desde_cero (r : Vieja t) : Llega (n t) h 6 := by
  rcases r with a|a|a
  · obtain ⟨m,j,p,l,e,w⟩ := DesplazaCuatro.identidad (h:=h) a
    exact ⟨m,j,p,l,e,by omega⟩
  · have v : IntervaloImpar.testigo 212383 0 6 81 3 9 1391919=true := by decide +kernel
    obtain ⟨m,j,p,l,e,w⟩ := IntervaloImpar.suficiente v a
    obtain ⟨j',e',p'⟩ := IntervaloImpar.prolongar e (Nat.zero_le h)
    exact ⟨m,j',p,l,e',by unfold n; unfold IntervaloImpar.M at *; omega⟩
  have v : IntervaloImpar.testigo 212383 0 6 81 52 9 21690279=true := by decide +kernel
  obtain ⟨m,j,p,l,e,w⟩ := IntervaloImpar.suficiente v a
  obtain ⟨j',e',p'⟩ := IntervaloImpar.prolongar e (Nat.zero_le h)
  exact ⟨m,j',p,l,e',by unfold n; unfold IntervaloImpar.M at *; omega⟩

def Ver (m : Nat) := ∀ i, i≤24 → 100*243*2^i≤101*256*3^peso i (T m)

def previo (r d : Nat) : Bool :=
  let m := 512*n r/729-8+d
  decide (r%9=4 ∨ r=3 ∨ r=52 ∨ m%2≠1 ∨ 512*n r>729*m+5200 ∨
    729*m>512*n r+4000 ∨ (r=54 ∧ m=22518783) ∨ (r=80 ∧ m=33289343)) ||
    (List.range 25).any fun i => decide (101*256*3^peso i (T m)<100*243*2^i)

theorem ochenta_y_uno :
    (List.range 81).all (fun r => (List.range 16).all (previo r))=true := by decide +kernel

theorem reducir (a : ¬ Vieja t) (e : m%2=1)
    (c : 512*n t≤729*m+5200 ∧ 729*m≤512*n t+4000) (v : Ver m) :
    ∃ k, (t=54+81*k ∧ m=22518783+2^25*k) ∨ (t=80+81*k ∧ m=33289343+2^25*k) := by
  let r := t%81
  let k := t/81
  let d := m-(512*n r/729-8+2^25*k)
  have u : t=r+81*k := (Nat.mod_add_div t 81).symm
  have lr : r<81 := Nat.mod_lt _ (by decide)
  have rt : r=t%81 := rfl
  have ld : d<16 := by unfold d n; unfold n at c; omega
  let s := 512*n r/729-8+d
  have sm : m=s+2^25*k := by unfold s d n; unfold n at c; omega
  have gs := List.all_eq_true.mp ochenta_y_uno r (List.mem_range.mpr lr)
  have test := List.all_eq_true.mp gs d (List.mem_range.mpr ld)
  change previo r d=true at test
  simp only [previo,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with z|z
  · refine ⟨k,?_⟩
    unfold Vieja at a
    unfold s n at *
    omega
  obtain ⟨i,li,fin⟩ := List.any_eq_true.mp z
  have cmp := of_decide_eq_true fin
  have ci : i≤24 := Nat.le_of_lt_succ (List.mem_range.mp li)
  have mult : 2^24=2^i*2^(24-i) := by rw [← Nat.pow_add,Nat.add_sub_of_le ci]
  have pe : peso i (T m)=peso i (T s) := by
    have tt : T m=T s+2^24*(3*k) := by
      unfold T
      rw [if_neg (by omega : m%2≠0),if_neg (by omega : s%2≠0)]
      omega
    rw [tt,mult,Nat.mul_assoc,(alzar i _ _).2]
  have p := v i ci
  rw [pe] at p
  exact False.elim (Nat.not_lt.mpr p cmp)

theorem ahorro (ini : 16≤h)
    (eq : iterar (h+8) (T (33289343+2^25*k))=iterar h (n (80+81*k)))
    (pe : peso (h+8) (T (33289343+2^25*k))=peso h (n (80+81*k))+5) :
    Llega (n (80+81*k)) h 2 := by
  let x := 39992319+2^11*(3^9*k)
  let u := T (33289343+2^25*k)
  have r : iterar 11 x=iterar 24 u ∧ peso 11 x+8=peso 24 u := by
    have a := alzar 11 39992319 (3^9*k)
    have b := alzar 25 33289343 k
    rw [show iterar 11 39992319=1153079347 by decide +kernel,
        show peso 11 39992319=10 by decide +kernel] at a
    rw [show iterar 25 33289343=1153079347 by decide +kernel,
        show peso 25 33289343=19 by decide +kernel] at b
    have o : (33289343+2^25*k)%2=1 := by omega
    rw [show 25=24+1 by decide] at b
    rw [iterar,peso,o] at b
    unfold x u
    rw [show 24+1=25 by decide] at b
    omega
  have f : 24+(h-16)=h+8 := by omega
  rw [← f,sumar] at eq
  rw [← f,junta] at pe
  refine ⟨x,11+(h-16),by unfold x; omega,by unfold x n; omega,?_,?_⟩
  · rw [sumar,r.1]
    exact eq
  change peso 24 u + peso (h-16) (iterar 24 u)=_ at pe
  rw [junta,r.1]
  omega

theorem procedencia (ini : 16≤h) (fin : h≤45)
    (a : ¬ Vieja t) (l : ¬ Llega (n t) h 2) (b : Llega (n t) h 6) :
    ∃ k, t=54+81*k ∧ Alto (n t) (h+8) (T (22518783+2^25*k)) ∧
      iterar (h+8) (T (22518783+2^25*k))=iterar h (n t) ∧
      peso (h+8) (T (22518783+2^25*k))=peso h (n t)+5 := by
  have no : ¬ Llega (n t) h 4 := by
    intro g
    exact (DesplazaCuatro.ciento_dieciseis t h (by omega) |>.mp g).elim l (fun d => a (.inl d))
  have st : 212383≤n t := by unfold n; omega
  have cw := cota_peso h (n t)
  have pn : 100*(peso h (n t)+1)≤n t := by omega
  have sn := alto (by omega : 0<n t) l rfl (by omega)
  obtain ⟨s,_,_,es,fs,su,eq,pe⟩ := DesplazaSeis.apertura (by omega) no b
  have c := DesplazaSeis.cerca fin pn sn eq pe su fs
  have ph : 3^peso (h+8) (T s)=243*3^peso h (n t) := by
    rw [pe,Nat.pow_add,Nat.mul_comm]
  have hb : 2^(h+8)=256*2^h := by rw [Nat.pow_add,Nat.mul_comm]
  obtain ⟨k,⟨u,rfl⟩|⟨u,rfl⟩⟩ := reducir a es c
    (fun i hi => piso pn sn su eq ph hb (by omega))
  · exact ⟨k,u,su,eq,pe⟩
  subst t
  exact False.elim (l (ahorro ini eq pe))

end PilotoSeis
#print axioms PilotoSeis.desde_cero
#print axioms PilotoSeis.procedencia
