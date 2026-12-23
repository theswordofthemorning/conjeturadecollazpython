import CodexBFaltaSetentaYDos
import CodexBLecturaDeEstados

/- Codex B · Peso mínimo común para un factor 73. Por debajo
   del umbral y con tres impares libres, la omisión es única. -/
namespace CodexBRelojDeSetentaYTres
open CodexBEstadosDelResto (estados acota finita)
open CodexBFaltaSetentaYDos (tabla)
open CodexBDosOrdenesUnPeso (tamano)
open CodexBSemillaDeProgresion (B)
open CodexBPesoNecesario (Estable)
open Set
variable {K d h r a b j y z : ℕ}
set_option maxHeartbeats 1300000

theorem tot : Nat.totient 73=3^2*8 := by
  rw [Nat.totient_prime (by decide : Nat.Prime 73)]
  decide

theorem lleno : estados 2 73 4=Iio 73 := by
  have l : 0<73 := by decide
  have p : 72<(estados 2 73 4).ncard := by
    by_contra! g
    have e := CodexBCrecimientoDelResto.crece l (by decide) (by decide)
      (by decide : 0<3) (k:=2) (by rw [tabla,tamano];exact g)
    rw [tabla] at e
    have v := congrArg Set.ncard e
    rw [tamano,tamano] at v
    omega
  apply Set.eq_of_subset_of_ncard_le (acota l) _ (finite_Iio _)
  rw [tamano];exact p

theorem umbral (d h : ℕ) (_t : 0<K) : Estable (B d h 73) K ↔ d+4≤K := by
  have e := fun (w : ℕ) (p : 0<w) =>
    CodexBRecortarLosTritos.decide_peso (by decide : 0<73)
      (by decide) (by decide) (by decide : Nat.Coprime 3 8) tot p d h
  constructor
  · intro l
    by_contra! f
    have g := CodexBMonotoniaDeRelojes.persiste l (by omega : K≤d+3)
    have a := ((e _ (by omega)).mp g).2
    rw [show d+3-d=3 by omega,min_eq_right (by omega),tabla] at a
    have v := congrArg Set.ncard a
    rw [tamano,tamano] at v
    omega
  intro l
  apply CodexBMonotoniaDeRelojes.persiste _ l
  rw [e _ (by omega),show d+4-d=4 by omega,min_eq_right (by omega),lleno]
  exact ⟨by omega,rfl⟩

theorem laboratorio (t : 0<K) : Estable 43057152 K ↔ 20≤K := umbral 16 2 t

theorem hueco (b j z : ℕ) :
    (∃ y∈estados 2 73 3, b+2^j*y ≡ z [MOD 73]) ↔ ¬ b+2^j*72 ≡ z [MOD 73] := by
  rw [tabla]
  have c := (by decide : Nat.Coprime 2 73).pow_left j
  constructor
  · rintro ⟨y,v,e⟩ u
    have q := Nat.ModEq.cancel_left_of_coprime c.symm
      (Nat.ModEq.add_left_cancel' b (e.trans u.symm))
    change y<72 at v
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : y<73)] at q
    omega
  intro g
  obtain ⟨y,a,p⟩ := CodexBDosOrdenesUnPeso.fija (by decide : 0<73) c b z
  rw [add_comm] at p
  have u : y≠72 := by rintro rfl;exact g p
  exact ⟨y,show y<72 by omega,p⟩

end CodexBRelojDeSetentaYTres
#print axioms CodexBRelojDeSetentaYTres.tot
#print axioms CodexBRelojDeSetentaYTres.lleno
#print axioms CodexBRelojDeSetentaYTres.umbral
#print axioms CodexBRelojDeSetentaYTres.laboratorio
#print axioms CodexBRelojDeSetentaYTres.hueco
