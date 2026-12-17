/- La visita anterior al propio y tiene plazo uniforme en las clases
   que cubre la fuente 3p. Si la valoración crece se cambia de visitante. -/
import ClasesEntrantes
import Reinicios
namespace TopeEntrante
open Salidas VecinasPrefijo TerminalesHuella IndiceTerminal InduccionImpares
open FuenteEntrante ClasesEntrantes RedHuellas

variable {p u a l x : Nat}

def Visita (p H : Nat) := ∃ w i, w<2*p+1 ∧ Elegido w ∧ 0<i ∧ i≤H ∧
    iterar i (origen w)=81*p+20

theorem final (p : Nat) : iterar 3 (72*p+17)=81*p+20 := by
  change T (T (T _))=_
  unfold T
  repeat' first | omega | split

theorem doble (p : Nat) : iterar 4 (2*(72*p+17)+1)=81*p+20 := by
  change T (T (T (T _)))=_
  unfold T
  repeat' first | omega | split

theorem baja (d : Datos p a u) (g : Sirve a u) (k : a<19) : Visita p 23 := by
  obtain ⟨l,q⟩ := (rama d).2
  have y := (clasificar d q).mpr g
  have v := paridad d
  have z : 1<fuente a u := by unfold fuente; omega
  have e : Elegido (codigo l) := (clasificacion _).mpr
    ⟨l,Or.inr ((dominio l).mp ⟨_,z,q⟩),rfl⟩
  have b := RelojFuente.fecha (RelojFuente.inicial q (reloj d)) (Nat.le_refl _)
  rw [Nat.sub_self] at b
  rcases RelojFuente.final b with r|r
  · refine ⟨_,a+1+3,y,e,by omega,by omega,?_⟩
    rw [InduccionImpares.valor,sumar,r,show 24*(3*p)+17=72*p+17 by omega,final]
  refine ⟨_,a+1+4,y,e,by omega,by omega,?_⟩
  rw [InduccionImpares.valor,sumar,r,show 24*(3*p)+17=72*p+17 by omega,doble]

def anterior (u : Nat) := 2^28*u-9

theorem traslado (h : 4*p+1=3^19*u) :
    anterior u<p ∧ Clases (anterior u) ∧ iterar 27 (9*anterior u+2)=72*p+17 := by
  have g : 0<u := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_zero] at h
    omega
  have m : 2^28*u<p := by
    have z : (4*2^28+5)*u≤4*p+1 := by
      rw [h]
      exact Nat.mul_le_mul_right u (by decide)
    clear h
    omega
  unfold anterior Clases
  refine ⟨by clear h; omega,by clear h m; omega,?_⟩
  have i : 9*(2^28*u-9)+2=134217649+2^27*(18*u-1) := by clear h m; omega
  have f : 1162261466+3^19*(18*u-1)=72*p+17 := by
    have z : 3^19≤4*p+1 := h.symm ▸ Nat.le_mul_of_pos_right _ g
    rw [Nat.mul_sub,Nat.mul_left_comm,← h,Nat.mul_one]
    clear h i m
    omega
  have y := Reinicios.alzar 27 134217649 (18*u-1)
  have b : iterar 27 134217649=1162261466 ∧ Reinicios.peso 27 134217649=19 :=
    by decide +kernel
  rw [b.1,b.2] at y
  rw [i,y.1,f]

theorem representado (c : Clases l) (g : l<p) :
    codigo l<2*p+1 ∧ Elegido (codigo l) :=
  ⟨by unfold codigo; split <;> omega,(clasificacion _).mpr ⟨l,Or.inr c,rfl⟩⟩

theorem alta (h : 4*p+1=3^19*u) : Visita p 30 ∧ Menor (2*p+1) (p+1) 27 := by
  obtain ⟨g,c,r⟩ := traslado h
  clear h
  obtain ⟨k,e⟩ := representado c g
  constructor
  · refine ⟨_,27+3,k,e,by decide,by decide,?_⟩
    rw [InduccionImpares.valor,sumar,r,final]
  obtain ⟨s,b⟩ := hay (show 0<54*p+13 by omega)
  have i : Hoja (81*p+20) s :=
    FechasTerminales.paso (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))) b
  have j : Hoja (iterar 27 (9*anterior u+2)) s := by
    rw [r]
    exact FechasTerminales.paso (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)) b
  refine ⟨_,k,e,?_⟩
  rw [InduccionImpares.valor,EntrarBloques.origenDerecho,
    show 9*(9*p+2)+2=81*p+20 by omega]
  exact .unir (.hoja (l:=p) (by omega) (Or.inr rfl) ⟨0,by decide,i⟩)
    (.vuelta (.hoja (l:=anterior u) (by omega) (Or.inl rfl) ⟨27,by decide,j⟩))

theorem tope (d : Datos p a u) (g : Sirve a u) :
    Visita p 30 ∧ Menor (2*p+1) (p+1) 27 := by
  by_cases h : a<19
  · obtain ⟨w,i,o,c,b,y,v⟩ := baja d g h
    exact ⟨⟨w,i,o,c,b,by omega,v⟩,descenso d g (by omega) (by omega)⟩
  obtain ⟨r,f⟩ := Nat.exists_eq_add_of_le (by omega : 19≤a)
  have t := d.1
  rw [f,Nat.pow_add,Nat.mul_assoc] at t
  exact alta t

end TopeEntrante
#print axioms TopeEntrante.baja
#print axioms TopeEntrante.traslado
#print axioms TopeEntrante.alta
#print axioms TopeEntrante.tope
