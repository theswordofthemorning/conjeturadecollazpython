/- El origen derecho lleva un reloj propio de cero, uno o dos.
   Antes de verlo agotado sólo aparece su terminal distinguido. -/
import BloquesCodigo
namespace EntrarBloques
open Salidas TerminalesHuella VecinasPrefijo IndiceTerminal InduccionImpares
open PrimerCodigo BloquesCodigo FuenteTerminal RelojFuente

def Datos (p r v z : Nat) :=
  r≤2 ∧ 8≤z ∧ 27*p+7=2^(r+1)*v ∧ 3^r*v+1=4*z

variable {p r v z : Nat}

theorem rangos (d : Datos p r v z) :
    v%2=1 ∧ 27*(2*p+1)≤16*z+9 ∧ 4*z+18<27*(2*p+1) := by
  obtain ⟨a,b,f,g⟩ := d
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl <;> omega

theorem origenDerecho (p : Nat) : origen (2*p+1)=9*(9*p+2)+2 := by
  unfold origen
  split <;> omega

theorem reloj (d : Datos p r v z) : Reloj (54*p+13) (z-1) r := by
  have o := (rangos d).1
  obtain ⟨a,b,f,g⟩ := d
  exact ⟨v,by rw [show r+2=r+1+1 by omega,Nat.pow_succ',Nat.mul_assoc]; omega,o,
    by rw [Nat.pow_add,Nat.mul_comm (3^r),Nat.mul_assoc]; omega⟩

theorem base (d : Datos p r v z) :
    Indice (54*p+13) (9*p+2) ∧ Fuente (z-1) (54*p+13) := by
  have paridad : p%2=1 := by
    have j := d.2.2.1
    rw [Nat.pow_succ',Nat.mul_assoc] at j
    omega
  obtain ⟨a,h,o,f⟩ := reloj d
  have y : FinImpar (54*p+13) (36*(z-1)+27) := ⟨r+2,a,h,o,f⟩
  have t : Terminal (54*p+13) := (clase (by omega)).mpr
    (Or.inr ⟨by omega,_,y,by omega⟩)
  obtain ⟨n,g⟩ := corresponde (by omega) t (by omega)
  have := TerminalesHuella.unico y (FuenteTerminal.valor g).1
  rw [show z-1=n by omega]
  exact ⟨⟨by omega,t,Or.inr (by omega)⟩,g⟩

theorem elegido (d : Datos p r v z) : Elegido (2*p+1) := by
  have a := (base d).1
  refine (clasificacion _).mpr ⟨9*p+2,Or.inr ((dominio _).mp
    ⟨_,by omega,a⟩),?_⟩
  unfold codigo
  split <;> omega

theorem inicial (d : Datos p r v z) : grande (2*p+1) z := by
  intro s f
  rw [FuenteTerminal.unica f (base d).2]
  omega

theorem antes (d : Datos p r v z) {i s : Nat} (m : i<r)
    (h : Hoja (iterar i (origen (2*p+1))) s) : 27*(2*p+1)≤s+14 := by
  obtain ⟨b,f⟩ := base d
  rw [origenDerecho] at h
  rcases (HojasFuente.prefijo b f (reloj d) (Nat.le_of_lt m) (t:=s)).mp
    ⟨i,Nat.le_refl _,h⟩ with w|w <;> omega

theorem entrada (d : Datos p r v z) : iterar r (origen (2*p+1))=nodo z := by
  obtain ⟨a,b,f,g⟩ := d
  have h : origen (2*p+1)+1=2^r*(6*v) := by
    rw [origenDerecho,Nat.mul_left_comm]
    rw [Nat.pow_succ',Nat.mul_assoc] at f
    omega
  have e := Triangulo.racha _ _ _ h
  rw [Nat.mul_left_comm] at e
  unfold nodo
  omega
end EntrarBloques
#print axioms EntrarBloques.elegido
#print axioms EntrarBloques.antes
#print axioms EntrarBloques.entrada
