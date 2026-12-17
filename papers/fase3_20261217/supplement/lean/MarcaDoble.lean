/- Las palabras construidas se traducen en primeros eventos
   con índices distintos y retorno al nivel elegido. -/
import AscensoDoble
namespace MarcaDoble
open Salidas PalabrasExcursion AscensoDoble DosLadosDensos PrimeraMarca
open AlturaMarcas SeleccionMarcas
variable {x y n w i j l k M X Y : Nat}

def indice (n x : Nat) := iterar (n+12) x/36

theorem cima (p : Ambos n w x) (u : i≤n) : iterar i x≤iterar n x := by
  have v : 2*(n-i)≤3*(w-cuenta i x) := p.2.2 _ u
  have b := geometrica v
  have a : 2^(n-i)≤3^(w-cuenta i x) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=n-i) (by decide : 0<27))
    exact Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
  have c := (entre u p.1.1).1
  apply MarcaAscendente.bajoFin u
  rw [p.1.1]
  calc
    _ = 2^i*2^(n-i)*3^(cuenta i x) := by rw [← Nat.pow_add,Nat.add_sub_of_le u]
    _ ≤ 2^i*3^(w-cuenta i x)*3^(cuenta i x) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)
    _ = _ := by rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel c]

theorem ascenso (p : Forma n w k l x) :
    Denso (n+12) x ∧ cuenta (n+12) x=w+12 ∧ x%16=15 := by
  have a := pegar p.1.2 (lleno p.2.1)
  have d := racha p.1.1
  rw [show (2:Nat)^4=16 by decide,show (3:Nat)^4=81 by decide] at d
  exact ⟨a.1.2,a.1.1,by omega⟩

theorem alto (p : Forma n w k l x) (b : X<4*x) (c : x+9≤2*X)
    (s : 8*2^(n+12)*M≤3^(w+12)*X) (t : 3^(w+12)*X≤24*2^(n+12)*M) :
    2*M<iterar (n+12) x ∧ iterar (n+12) x<48*M := by
  obtain ⟨d,e,_⟩ := ascenso p
  have a := CapasPrefijos.multiplicador (n+12) x
  have f := correccion d
  rw [e] at a f
  have r := Nat.mul_lt_mul_of_pos_left b (Nat.pow_pos (n:=w+12) (by decide : 0<3))
  have q := Nat.mul_le_mul_left (3^(w+12)) c
  rw [Nat.mul_left_comm _ 4] at r
  rw [Nat.mul_left_comm _ 2] at q
  rw [Nat.mul_assoc 8] at s
  rw [Nat.mul_assoc 24] at t
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=2^(n+12))
    rw [Nat.mul_left_comm _ 2]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(n+12))
  rw [Nat.mul_left_comm _ 48]
  omega

theorem evento (p : Forma n w k l x)
    (b : 2*M<iterar (n+12) x) (c : iterar (n+12) x<48*M) :
    iterar (n+12) x=36*indice n x+26 ∧ Primera M x (indice n x) ∧
    iterar (n+12+2) x=27*indice n x+20 := by
  have r := racha p.2.1
  rw [← sumar,show (2:Nat)^12=4096 by decide,show (3:Nat)^12=531441 by decide] at r
  have previo : iterar n x≤M := by omega
  have m := congrArg (fun j : Nat => j%9) r
  change (4096*(iterar (n+12) x+1))%9=(531441*(iterar n x+1))%9 at m
  rw [Nat.mul_mod,Nat.mul_mod 531441,show 4096%9=1 by decide,show 531441%9=0 by decide,
    Nat.one_mul,Nat.zero_mul,Nat.mod_mod] at m
  clear r
  have a := p.2.2.1
  have d := p.2.2.2.1
  unfold T at d
  rw [if_pos a] at d
  have v : iterar (n+12) x=36*indice n x+26 := by unfold indice; omega
  refine ⟨v,MarcaAscendente.distingue (k:=n) (r:=12) ?_ ?_ v (by omega),?_⟩
  · intro i u
    exact Nat.le_trans (cima p.1.2 (by omega)) previo
  · intro i u g
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [sumar]
    exact impares p.2.1 (by omega)
  rw [sumar (n+12) 2,v]
  change T (T (36*indice n x+26))=_
  unfold T
  split <;> split <;> omega

theorem distingue (p : Forma n w k l x) (q : Forma n w k l y)
    (a : iterar (n+12) x=36*indice n x+26) (b : iterar (n+12) y=36*indice n y+26)
    (e : indice n x=indice n y) : x=y := by
  obtain ⟨r,s,t⟩ := ascenso p
  obtain ⟨u,v,z⟩ := ascenso q
  exact inyectiva r u (s.trans v.symm) (by omega) (t.trans z.symm)

theorem visible (p : Forma n w k l x) (g : 0<x) (r : x≤X)
    (b : 2*M<iterar (n+12) x) (c : iterar (n+12) x<48*M)
    (a : 2^k≤M) (u : 3^l*(64*M)≤2^k*(Y+1)) :
    Visible M X Y k (indice n x) := by
  obtain ⟨e,h,d⟩ := evento p b c
  refine ⟨⟨x,g,r,h⟩,k,Nat.le_refl _,Nat.le_of_lt_succ ?_⟩
  have v := p.2.2.2.2
  rw [d] at v
  have t := RetornoExcursion.final k (27*indice n x+20)
  rw [v] at t
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le t
    (Nat.le_trans (Nat.mul_le_mul_left _ (by omega : 27*indice n x+20+2^k≤64*M)) u))

end MarcaDoble
#print axioms MarcaDoble.cima
#print axioms MarcaDoble.ascenso
#print axioms MarcaDoble.alto
#print axioms MarcaDoble.evento
#print axioms MarcaDoble.distingue
#print axioms MarcaDoble.visible
