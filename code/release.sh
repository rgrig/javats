#!/bin/bash
W=$(mktemp -d)
echo "working in $W"
V=$(git rev-list HEAD -n 1 --abbrev-commit)
echo "preparing version $V"
mkdir $W/javats-$V
cp -r src cfg simper tm _tags Dockerfile build.sh $W/javats-$V
cd $W && tar caf javats-$V.tar.bz2 javats-$V && cd -
aws s3 cp $W/javats-$V.tar.bz2 s3://rgrig-data-for-papers/javats-$V.tar.bz2
rm -rf $W/javats-$V.tar.bz2 $W/javats-$V
sed "s/VERSION/$V/" Dockerfile > $W/Dockerfile
echo "please make this file public: s3://rgrig-data-for-papers/javats-$V.tar.bz2"
echo "then run the following command:"
echo "  docker build -t rgrig/javats:$V $W"
