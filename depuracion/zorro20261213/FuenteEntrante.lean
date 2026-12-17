/- La bifurcación de índice 3p tiene como segunda rama el hijo R
   del origen derecho p. Se identifica el otro origen por su terminal. -/
import AtajoDerecho
import CuentaRegreso
namespace FuenteEntrante
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal IndiceTerminal
open InduccionImpares RelojFuente RedHuellas

def Datos (p a u : Nat) := 4*p+1=3^a*u ∧ u%3≠0
def Q (a u : Nat) := 2^(a+2)*u
def fuente (a u : Nat) := 2*Q a u-1

variable {p a u l H L : Nat}

theorem existe (p : Nat) : ∃ a u, Datos p a u :=
  CuentaRegreso.factor (4*p+1) (by omega)

theorem paridad (d : Datos p a u) : u%2=1 ∧ Q a u%4=0 ∧ Q a u%3≠0 := by
  obtain ⟨b,r⟩ := d
  have e := congrArg (fun n => n%2) b
  change (4*p+1)%2=_%2 at e
  rw [Nat.mul_mod (3^a),Nat.pow_mod 3 a 2] at e
  simp at e
  have k : 2^(a+2)%3≠0 := ParametrosCodigo.dosMod _
  unfold Q
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.pow_add,Nat.mul_right_comm]; omega
  rw [Nat.mul_mod]
  rcases (show 2^(a+2)%3=1 ∨ 2^(a+2)%3=2 by omega) with h|h <;> rw [h] <;> omega

theorem reloj (d : Datos p a u) : Reloj (fuente a u) (3*p) (a+1) := by
  obtain ⟨o,_,r⟩ := paridad d
  refine ⟨u,?_,o,?_⟩
  · unfold fuente
    rw [show a+1+2=a+2+1 by omega,Nat.pow_succ',Nat.mul_assoc]
    change _=2*Q a u
    omega
  rw [show a+1+2=a+3 by omega,Nat.pow_add,Nat.mul_right_comm]
  have := d.1
  omega

theorem rama (d : Datos p a u) :
    Fuente (3*p) (fuente a u) ∧ ∃ l, Indice (fuente a u) l := by
  have c := paridad d
  obtain ⟨v,y,o,b⟩ := reloj d
  have i : FinImpar (fuente a u) (36*(3*p)+27) := ⟨_,_,y,o,b⟩
  have g : 1<fuente a u := by unfold fuente; omega
  have t : Terminal (fuente a u) := (clase (by omega)).mpr
    (Or.inr ⟨by unfold fuente; omega,_,i,by omega⟩)
  obtain ⟨n,h⟩ := corresponde (by omega) t (by omega)
  have := TerminalesHuella.unico i (valor h).1
  rw [show n=3*p by omega] at h
  exact ⟨h,IndiceTerminal.existe (by omega) t⟩

theorem entrada (d : Datos p a u) (q : Indice (fuente a u) l) (h : a+1≤H) :
    ∃ t, Hoja (81*p+20) t ∧ Hojas H (9*l+2) t := by
  obtain ⟨t,b⟩ := hay (show 0<18*(3*p)+13 by omega)
  have e : Hojas (a+1) (9*l+2) t := (HojasFuente.prefijo q (rama d).1
    (reloj d) (Nat.le_refl _)).mpr (Or.inr ⟨rfl,b⟩)
  obtain ⟨i,paso,v⟩ := e
  exact ⟨t,FechasTerminales.paso (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))) b,
    i,by omega,v⟩

theorem menor (d : Datos p a u) (q : Indice (fuente a u) l)
    (b : codigo l<2*p+1) (g : p<L) (h : a+1≤H) : Menor (2*p+1) L H := by
  have v := paridad d
  have k : 1<fuente a u := by unfold fuente; omega
  have z : Elegido (codigo l) := (clasificacion _).mpr ⟨l,Or.inr
    ((dominio l).mp ⟨_,k,q⟩),rfl⟩
  obtain ⟨s,t,r⟩ := entrada d q h
  obtain ⟨_,m,w⟩ := EncuentroFlechas.cabe (v:=codigo l) (L:=L) (by omega)
  refine ⟨codigo l,b,z,.unir (y:=s) (.hoja g (Or.inr ?_) ⟨0,by omega,?_⟩)
    (.vuelta (.hoja m w ?_))⟩
  · rw [EntrarBloques.origenDerecho]; omega
  · rw [EntrarBloques.origenDerecho,show 9*(9*p+2)+2=81*p+20 by omega]
    exact t
  rw [InduccionImpares.valor]
  exact r

end FuenteEntrante
#print axioms FuenteEntrante.existe
#print axioms FuenteEntrante.reloj
#print axioms FuenteEntrante.rama
#print axioms FuenteEntrante.entrada
#print axioms FuenteEntrante.menor
