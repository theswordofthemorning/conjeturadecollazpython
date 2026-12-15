/- Control finito de los bloques de rotación de Gatas y Ratón.
   Se cotejan coeficientes, pendientes y árboles inversos por cálculo en el núcleo. -/
namespace Rotacion
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def sube : List Nat := [1,1,0,1,1,0,1,1,0,1,0,1,1,0,1,1,0,1,0]
def baja : List Nat := [1,1,1,0,1,0,1,1,0,1,0,1,1,0,1,1,0,1,0,1,1,0,1,1,0,1,0]
def salida : List Nat := [1,1,1,0,1,1,1,0,0]
def cola : List Nat := [1,0,1,1,0,1,1,0,1,1,0,1,1,0,1,1,0,0,1,1,1,0,1,1,0,1,1,0,1,1,0,1,1,0,1,0,0,1,1,0,1]

def peso : Nat → Nat → Nat
  | 0,_ => 0
  | j+1,t => max (peso j (2*t)) (if t%3=2 then peso j ((2*t-1)/3)+1 else 0)

-- M y N son los coeficientes de M*y=N*x+c.
def M (z : Nat) := 3^(z-1)
def N (z : Nat) := if z=0 then 3 else 1

structure Estado where
  z : Nat
  c : Nat
  t : Nat
  u : Nat
  v : Nat
deriving BEq

def seguir (e : Estado) (a : Nat) : Estado :=
  let b := (a+e.c)%2
  let z := e.z+a-b
  let c := (3^b*M z*e.c+b*M z*M e.z-a*N z*M e.z)/(2*M e.z)
  ⟨z,c,(3^a*e.t+a)*122%243,e.u*3^a,2*e.v⟩

def revisar (l d h r j : Nat) (e : Estado) (a : Nat) : Bool :=
  let f := seguir e a
  let b := (a+e.c)%2
  a≤1 && b≤e.z+a && e.c>0 &&
    (3^b*M f.z*N e.z==3^a*N f.z*M e.z) &&
    (3^b*M f.z*e.c+b*M f.z*M e.z==(2*f.c+a*N f.z)*M e.z) &&
    2*N f.z*f.u*h≤17*f.v*r &&
    (List.range (j+1)).all fun k => 3^(peso k f.t)*f.v*d≤2^k*f.u*l

def comprobar (l d h r j : Nat) (fin : Estado) : Estado → List Nat → Bool
  | e,[] => e==fin
  | e,a::as => revisar l d h r j e a && comprobar l d h r j fin (seguir e a) as

def inicio : Estado := ⟨0,7,118,1,1⟩

theorem bloques :
    comprobar 1 1 1 1 0 ⟨0,7,118,3^12,2^19⟩ ⟨1,1,0,1,1⟩ sube &&
    comprobar 1 1 557056 531441 5 ⟨0,7,118,3^12,2^19⟩ inicio sube &&
    comprobar (2^27) (3^17) 17 16 5 ⟨0,7,118,3^17,2^27⟩ inicio baja &&
    comprobar 1 1 17 16 5 ⟨1,7,175,729,256⟩ inicio (salida.take 8) &&
    comprobar 1 1 17 16 0 ⟨0,11,209,729,512⟩ inicio salida &&
    comprobar 262144 177147 146028888064 94143178827 0
      ⟨1,0,101,3^26,2^41⟩ ⟨0,11,209,1,1⟩ cola := by decide +kernel

def resto (w : List Nat) :=
  w.foldl (fun t a => (3^a*t+a)*((3^15+1)/2)%3^15) 0

theorem sitio : resto (sube++salida) = 7355576 ∧ resto (baja++salida) = 7355576 ∧
    (List.range 16).map (fun j => peso j 7355576) =
    [0,1,1,2,3,3,3,4,5,6,6,7,7,8,9,9] := by decide +kernel

#print axioms bloques
#print axioms sitio

end Rotacion
