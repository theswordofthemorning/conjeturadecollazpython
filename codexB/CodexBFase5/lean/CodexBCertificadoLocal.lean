import CodexBVecindad

/- Codex B · Se decide una vuelta dentro de un árbol inverso de
   profundidad acotada, salvo la cubierta explícita contada en Vecindad. -/
namespace CodexBCertificadoLocal
open Salidas Finset CodexBFila CodexBPrimerExceso CodexBMarcasAltura
open CodexBDespuesCima CodexBColaEntera CodexBVecindad
variable {x y i d k D J b : ℕ}

def Escala (D x : ℕ) := 2^D≤x ∧ x<2^(1+D)
def Corto (b H : ℕ) := ∀ y, y≤b → Sale b y (b+1) →
  ∀ i, iterar i y=b+1 → (∀ j<i, iterar j y≤b) → i<H
def Certificado (J x : ℕ) := ∃ b, Cierra b x ∧ b+1<2^J*x ∧ Corto b (78*J)

theorem corta_salida (g : 2^D≤b+1) (h : b+1<2^(J+1+D))
    (t : b+1 ∉ largo D J) : Corto b (78*J) := by
  intro z l _ i r f
  by_contra! w
  obtain ⟨e,q⟩ := Nat.exists_eq_add_of_le w
  rw [add_comm] at q
  rw [q,sumar] at r
  have u : iterar e z≤b+1 := by
    by_cases d : e=i
    · subst e;rw [←sumar,←q] at r;omega
    exact (f _ (by omega)).trans (by omega)
  apply t
  exact mem_image.mpr ⟨iterar e z,CodexBColaEntera.mem.mpr
    ⟨by omega,by rw [r,pow_zero,one_mul];exact g⟩,r⟩

theorem temprano (e : Escala D x) (g : Tope x (52*J) b i) (l : x≤b)
    (w : x∉tardio D J) : i<J := by
  by_contra! t
  apply w
  refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by have := g.1;omega),t⟩,?_⟩
  exact CodexBColaEntera.mem.mpr ⟨e.2,by rw [g.2.1];simp;have := e.1;omega⟩

theorem bajo (e : Escala D x) (d : 78*J≤D) (u : x∉final_alto D J) :
    iterar (52*J) x<2^(D-2*J) := by
  by_contra! t
  apply u
  refine CodexBColaEntera.mem.mpr ⟨e.2,?_⟩
  exact le_trans (by rw [←pow_add,Nat.add_sub_of_le (by omega : 2*J≤D)])
    (Nat.mul_le_mul_left (2^(2*J)) t)

theorem cierra (p : Admite x) (e : Escala D x) (h : x≤b) (g : Tope x (52*J) b i)
    (u : iterar (52*J) x<2^(D-2*J)) (t : Corto b (78*J))
    (l : b+1∉rapido D J) : Cierra b x := by
  rcases disyuntiva p h g with a|⟨z,_,f,r⟩
  · exact a
  obtain ⟨w,j,k⟩ := hasta r
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show D-2*J≤D by omega)
  have q := t z (by have := e.1;omega) r w j k
  exact (l (j ▸ posterior (mem_range.mpr (f.trans_lt u)) q)).elim

theorem certificado (p : Admite x) (e : Escala D x) (h : 0<J) (d : 78*J≤D)
    (w : x∉fuera D J) : Certificado J x := by
  unfold fuera at w
  rw [mem_union,mem_union] at w
  push Not at w
  obtain ⟨b,i,l,g⟩ := maximo p (show 0<52*J by omega)
  have r := temprano e g l w.1.1
  have f : b+1<2^J*x := by
    have u := CodexBReservaCaja.cota x i
    rw [g.2.1] at u
    exact u.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right
      (by decide) r) (show 0<x by have := p.1;omega))
  have k : b+1<2^(J+1+D) := by
    rw [add_assoc,pow_add _ J]
    exact f.trans (Nat.mul_lt_mul_of_pos_left e.2 (by positivity))
  have neg : b+1∉largo D J ∪ rapido D J := by
    intro m
    exact w.2 (CodexBVecindad.anterior (g.2.1 ▸ m : iterar i x ∈ _) r)
  rw [mem_union] at neg
  have c := corta_salida (by have := e.1;omega : 2^D≤b+1) k (fun s=>neg (.inl s))
  exact ⟨b,cierra p e l g (bajo e d w.1.2) c (fun s=>neg (.inr s)),f,c⟩

end CodexBCertificadoLocal

#print axioms CodexBCertificadoLocal.corta_salida
#print axioms CodexBCertificadoLocal.temprano
#print axioms CodexBCertificadoLocal.bajo
#print axioms CodexBCertificadoLocal.cierra
#print axioms CodexBCertificadoLocal.certificado
