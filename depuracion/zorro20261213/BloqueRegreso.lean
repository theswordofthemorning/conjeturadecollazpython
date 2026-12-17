/- Intersección de las barreras del ascenso y del regreso. -/
import PrefijoRegreso
namespace BloqueRegreso
open Salidas PalabrasExcursion AscensoDoble DobleBalota ProductoPalabras
open PrefijoRegreso BalotaRegreso MarcaDoble
variable {n w k l x h M X : Nat}

def FormaAcotada (n w k l x : Nat) := Forma n w k l x ∧ Suave k (iterar (n+12+2) x)

theorem final (k l : Nat) :
    Bloque (2+k) (buenas k l) (fun y => y%2=0 ∧ T y%2=1 ∧ Vuelta k l (iterar 2 y)) := by
  have s : Bloque (1+k) (1*buenas k l) (fun y => y%2=1 ∧ Vuelta k l (T y)) :=
    producto (letra (by decide : 1≤1)) (fija _) (realizar k l) (fun _ p q => ⟨p,q⟩)
  have b := producto (R:=fun y => y%2=0 ∧ T y%2=1 ∧ Vuelta k l (iterar 2 y))
    (letra (by decide : 0≤1)) (fija _) s (fun _ p q => ⟨p,q⟩)
  simpa only [← Nat.add_assoc,Nat.one_mul] using b

theorem familia (n w k l : Nat) :
    Bloque (4+n+(12+(2+k))) (comunes n w*buenas k l) (FormaAcotada (4+n) (4+w) k l) := by
  have e : Estable (4+n) (Inicio (4+n) (4+w)) := by
    intro x t h
    exact ⟨(TrasladoSufijo.previo x (4+n) t 4 (by omega)).trans h.1,
      DosLadosDensos.estable _ _ _ _ h.2⟩
  have d : Estable 12 (fun x => cuenta 12 x=12) :=
    fun x t h => (TrasladoSufijo.trasladar x 12 t).1.trans h
  have b := producto (R:=fun y => cuenta 12 y=12 ∧ iterar 12 y%2=0 ∧
    T (iterar 12 y)%2=1 ∧ Vuelta k l (iterar 2 (iterar 12 y)))
    (todos 12) d (final k l) (fun _ p q => ⟨p,q⟩)
  rw [Nat.one_mul] at b
  apply producto (inicio n w) e b
  rintro y p ⟨a,t,u,v,z⟩
  unfold FormaAcotada Forma
  rw [sumar (4+n+12) 2,sumar (4+n) 12]
  exact ⟨⟨p,a,t,u,v⟩,z⟩

theorem extremo (p : Forma n w k l x) (g : n+12<h) (t : x<2^h) : x+9≤2^h := by
  obtain ⟨_,_,a⟩ := ascenso p
  obtain ⟨j,b⟩ : ∃ j, h=n+12+1+j := Nat.exists_eq_add_of_le g
  have v : 2^h=16*2^(h-4) := by
    rw [show (16:Nat)=2^4 by decide,← Nat.pow_add,show 4+(h-4)=h by omega]
  have y : x+1≠2^h := by
    intro z
    rw [b,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc] at z
    have d := Triangulo.racha (n+12) x _ z
    rw [← Nat.mul_assoc,Nat.mul_right_comm] at d
    have := p.2.2.1
    omega
  omega

theorem altura (p : Forma n w k l x) (b : x+9≤X)
    (t : 3^(w+12)*X≤24*2^(n+12)*M) : iterar (n+12) x<24*M := by
  obtain ⟨d,e,_⟩ := ascenso p
  have u := AlturaMarcas.correccion d
  rw [e] at u
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(n+12))
  rw [Nat.mul_left_comm _ 24]
  rw [Nat.mul_assoc 24] at t
  exact Nat.lt_of_lt_of_le u (Nat.le_trans (Nat.mul_le_mul_left _ b) t)

end BloqueRegreso
#print axioms BloqueRegreso.familia
#print axioms BloqueRegreso.extremo
#print axioms BloqueRegreso.altura
