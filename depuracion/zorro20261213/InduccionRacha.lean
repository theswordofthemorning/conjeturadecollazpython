/- En la obligación derecha se conservan sólo las fechas que pueden dar
   el primer contacto, la reunión directa o el corte propio. -/
import FechasDerecha
import CuatroDerecha
namespace InduccionRacha
open Salidas TresUnos RaicesGrafo InduccionAisladas InduccionTresClases
open FechasDerecha FalloMenor

def Corte (k H : Nat) := ∃ i, i≤H ∧ 108*3^(peso i (81*k+20))<2^i ∧
    0<iterar i (81*k+20) ∧ 12*(iterar i (81*k+20)+1)≤9*k+2

theorem pesoCorte {i k : Nat} (h : 12*(iterar i (81*k+20)+1)≤9*k+2) :
    108*3^(peso i (81*k+20))<2^i := by
  let q := 3^(peso i (81*k+20))
  have a : 0<q := Nat.pow_pos (by decide)
  have b : q*(81*k+21)≤2^i*(iterar i (81*k+20)+1) := EntradaDirecta.techo _ _
  have e := Nat.mul_le_mul_left 12 b
  rw [Nat.mul_left_comm 12 (2^i)] at e
  have t := Nat.le_trans e (Nat.mul_le_mul_left (2^i) h)
  apply Nat.lt_of_mul_lt_mul_right (a:=9*k+2)
  apply Nat.lt_of_lt_of_le _ t
  change 108*q*(9*k+2)<12*(q*(81*k+21))
  rw [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_left_comm 12 q]
  exact Nat.mul_lt_mul_of_pos_left (by omega) a

theorem salida {k s H : Nat} (g : 0<k) (e : Racha k s) :
    Apoyo k H (81*k+20) ∨ Directa k H ↔ Revisar k H s ∨ Corte k H := by
  rw [← contactos g e]
  constructor
  · rintro ((c|⟨i,t,p,u⟩)|d)
    · exact Or.inl (Or.inl c)
    · exact Or.inr ⟨i,t,pesoCorte u,p,u⟩
    exact Or.inl (Or.inr d)
  rintro ((c|d)|⟨i,t,_,p,u⟩)
  · exact Or.inl (Or.inl c)
  · exact Or.inr d
  exact Or.inl (Or.inr ⟨i,t,p,u⟩)

theorem doce {k H : Nat} (h : 4≤H) (w : k%27=12) : Apoyo k H (81*k+20) := by
  obtain ⟨i,a,l,b,j,p,r,t,f⟩ := (CuatroDerecha.hasta k).mpr w
  exact Or.inl ⟨l,b,i,j,p,r,by omega,by omega,f⟩

def Obligacion (k H s : Nat) :=
  k%27≠12 → Apoyo k H (9*k+2) → ¬Revisar k H s → ¬Corte k H → Bien k

theorem conservar {k s H : Nat} (g : 0<k) (e : Racha k s) (h : 4≤H) :
    Derecha k H ↔ Obligacion k H s := by
  constructor
  · intro p _ a r t
    have n : ¬(Apoyo k H (81*k+20) ∨ Directa k H) := fun z =>
      ((salida g e).mp z).elim r t
    exact p a (fun z => n (Or.inl z)) (fun z => n (Or.inr z))
  intro p a t d
  have n : ¬(Revisar k H s ∨ Corte k H) := fun z =>
    ((salida g e).mpr z).elim t d
  exact p (fun z => t (doce h z)) a (fun z => n (Or.inl z)) (fun z => n (Or.inr z))

theorem reduccion : UnaClase.Todas ↔ ∀ k, 0<k → ∀ s, Racha k s →
    Obligacion k (plazo k) s ∧ (Candidato k → Izquierda k (plazo k)) := by
  have p (k : Nat) : 4≤plazo k := by
    unfold plazo altura
    have := Nat.le_max_left 20 k.log2
    omega
  rw [InduccionTresClases.reduccion]
  constructor
  · intro u k g s e
    exact ⟨(conservar g e (p k)).mp (u k g).1,(u k g).2⟩
  intro u k g
  obtain ⟨s,e⟩ := existe k
  exact ⟨(conservar g e (p k)).mpr (u k g s e).1,(u k g s e).2⟩

#print axioms pesoCorte
#print axioms salida
#print axioms doce
#print axioms conservar
#print axioms reduccion
end InduccionRacha
