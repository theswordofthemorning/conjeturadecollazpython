/- Las dos decisiones del verificador son válidas para todos los
   levantamientos positivos, con el permiso en la decisión negativa. -/
import FiltroTres
namespace FiltroTres
open Salidas ProgresionesVisitante SelectorTres
open CribaIzquierda (trasladado termino pendiente)

theorem aceptar {m r a b t : Nat} {p : Fila} (g : 0<m*t+r)
    (s : admite m r a b p=true) : Dato p (m*t+r) (a*t+b) := by
  simp only [admite,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at s
  obtain ⟨⟨⟨e,f⟩,u⟩,w⟩ := s
  refine ⟨a/p.a*t+b/p.a,?_,?_⟩
  · rw [Nat.mul_add,← Nat.mul_assoc]
    have z := Nat.mul_le_mul_right t u
    rcases w with h|⟨⟨l,v⟩,h⟩
    · omega
    have t0 : 0<t := by
      by_cases h : t=0
      · simp [h,v] at g
      omega
    have i := Nat.mul_lt_mul_of_pos_right h t0
    omega
  have j := Nat.div_add_mod a p.a
  have k := Nat.div_add_mod b p.a
  rw [e,Nat.add_zero] at j
  rw [f] at k
  rw [Nat.mul_add,← Nat.mul_assoc,j,Nat.add_assoc,k]

theorem repetir {m r t : Nat} (h : permitido (m*t+r)=true) :
    normal (m*(t%27)+r)=true ∧
    (m%16=0 → r%16=14 → especial (m*(t%27)+r)=true) := by
  have e : (m*(t%27)+r)%27=(m*t+r)%27 := by
    rw [← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]
  have f : (m*(t%27)+r)%9=(m*t+r)%9 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27),e,Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)]
  simp only [permitido,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at h
  constructor
  · unfold normal
    rw [e,f]
    exact h.1
  intro a b
  have t1 : (m*t+r)%16=14 := by rw [Nat.add_mod,Nat.mul_mod,a,b]; omega
  unfold especial
  rw [e]
  exact h.2.resolve_left (by omega)

theorem excluir {m r a b t : Nat} {p : Fila} (h : permitido (m*t+r)=true)
    (n : 0<p.a) (s : imposible m r a b p=true) : ¬Dato p (m*t+r) (a*t+b) := by
  simp only [imposible,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq] at s
  rintro ⟨v,u,w⟩
  rcases s with (⟨e,f⟩|⟨e,f⟩)|q
  · have z := congrArg (fun x => x%p.a) w
    rw [Nat.add_mod,Nat.mul_mod,e,Nat.zero_mul,Nat.zero_mod,Nat.zero_add,Nat.mod_mod,
      Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.zero_add,Nat.mod_mod] at z
    exact f z
  · have z := Nat.mul_lt_mul_of_pos_left u n
    have j := Nat.mul_le_mul_right t e
    have i := congrArg (fun x => p.q*x) w
    simp only [Nat.mul_add,← Nat.mul_assoc] at z i
    rw [Nat.mul_comm p.q p.a] at i
    omega
  have z := List.all_eq_true.mp q (t%27) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have y := repetir h
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true'] at z
  rcases z with (z|⟨⟨o,v⟩,c⟩)|z
  · rw [y.1] at z; contradiction
  · rw [y.2 o v] at c; contradiction
  apply z
  let D := Nat.gcd (27*a) p.a
  have a0 : D ∣ 27*a := Nat.gcd_dvd_left _ _
  have b0 : D ∣ p.a := Nat.gcd_dvd_right _ _
  have j := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd a0 (t/27))
  have i := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd b0 v)
  have l : (27*a)*(t/27)+(a*(t%27)+b)=p.a*v+p.b := by
    rw [← w,Nat.mul_comm 27, Nat.mul_assoc,← Nat.add_assoc,← Nat.mul_add,Nat.div_add_mod]
  have f := congrArg (fun x => x%D) l
  simpa only [Nat.add_mod,j,i,Nat.zero_add,Nat.mod_mod] using f

theorem caso {k n r : Nat} (f : k%2^n=r) :
    k=2^n*(k/2^n)+r ∧ iterar n (9*k+2)=pendiente n r*(k/2^n)+termino n r ∧
    (iterar n (9*k+2))%9=termino n r%9 := by
  have a := Nat.div_add_mod k (2^n)
  rw [f] at a
  have b : iterar n (9*k+2)=pendiente n r*(k/2^n)+termino n r := by
    rw [Nat.add_comm _ (termino n r),← trasladado,Nat.add_comm r,a]
  refine ⟨a.symm,b,?_⟩
  rw [b,pendiente, Nat.mul_assoc, Nat.add_comm,Nat.add_mul_mod_self_left]

theorem encontrar {k n r : Nat} (p : 0<k) (f : k%2^n=r)
    (u : siempre n r=true) : Reloj k 3 (iterar n (9*k+2)) := by
  obtain ⟨a,b,c⟩ := caso f
  rw [seleccion,c]
  obtain ⟨t,m,w⟩ := List.any_eq_true.mp u
  have e := aceptar (t:=k/2^n) (by rw [← a];exact p) w
  rw [← a,← b] at e
  exact ⟨t,m,e⟩

theorem evitar {k n r : Nat} (h : permitido k=true) (f : k%2^n=r)
    (u : nunca n r=true) : ¬Reloj k 3 (iterar n (9*k+2)) := by
  obtain ⟨a,b,c⟩ := caso f
  rw [seleccion,c]
  rintro ⟨t,v,g⟩
  have e := List.all_eq_true.mp u t v
  have l : ∀ p ∈ tabla 3, 0<p.a := by decide +kernel
  rw [agrupacion _ (Nat.mod_lt _ (by decide))] at v
  have n := excluir (t:=k/2^n) (by rw [← a]; exact h) (l t (List.mem_filter.mp v).1) e
  rw [← a,← b] at n
  exact n g

#print axioms encontrar
#print axioms evitar
end FiltroTres
